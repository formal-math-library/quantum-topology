/-
The official signs of trajectories of the blow-up from signs in normal form.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.Supplements.DeterminantLine.Framing
import Canon.Lemmas.Supplements.Monopole.FramingSigns
import Canon.Lemmas.MonopoleFloer.Signs.PointSigns
import Canon.Lemmas.MonopoleFloer.Signs.WeightedSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialTrajectories

/-!
# Official signs of trajectories

Borders orient the classes of critical points and the trajectories in the complexes of monopole
Floer homology.  Signs of the linearised equations over the cylinder in normal form give the sign of
each trajectory, up to one sign for each class of critical points.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGluingSign_point`: the official signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGluingSign_point_relSign`: how they change
  with the framings.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_orientationData`: **orientations with given
  signs.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open Supplements.OperatorOrientation (relSign_framing_ofFraming)
open SingularInstanton (Border)
open FloerAnalysis.Orientation (stabilise stabilise_level isFraming_stabilise relSign_trans
  relSign_stabilise)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}

/-- The unit of the gauge group keeps borders. -/
private theorem transport_one (f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) :
    f.transport
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => ((1 : D.turns).1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => ((1 : D.turns).1 y : ℂ)⁻¹) =
      f :=
  transport_gaugePath_one f

/-- The sign of a path of points is the product of the signs of its border and of the borders of its
ends. -/
private theorem eventually_isGluingSign
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {γ : EReal → BlownUp D.Slice} {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, D.TripleTerm)} (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    {x y : D.Point} (h₀ : γ ⊥ = x.1) (h₁ : γ ⊤ = y.1)
    {β f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t)
      fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation y.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {ς : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)},
      IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1))
          D.jetTurns D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) ς →
      ∀ {βx βy : D.ComplexTerm}, βx.1 = D.sliceTerms B δ (⊥, ⊥) → βy.1 = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {s sf sg : ℤ}, IsSigned hδ (D.cylinderOperator B δ ⊤ 0)
          ((ς (.inl y) (.inl x)).carried D.pairJets D.pairLp) β s →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
          ((ς (.inl x) (.inr βx)).carried D.pairJets D.pairLp) f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤)
          ((ς (.inl y) (.inr βy)).carried D.pairJets D.pairLp) g sg → ∀ t,
          IsGluingSign D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t) β f g t ↔
            t = borderParity f ^ β.m * (sf * sg * s) := by
  have h2 := eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply hgap hβ (h₀ ▸ hf) (h₁ ▸ hg)
  filter_upwards [h2, eventually_moved_one_eq hD h h₀, eventually_moved_one_eq hD h h₁] with
    δ h2 hx hy hδ ς hς βx βy hβx hβy s sf sg hs hsf hsg t
  have h7 := h2 hδ (areSigns_carried (isInvertible_line_moved hD δ 1) hς) (x := .inl x)
    (x' := .inr βx) (y := .inl y) (y' := .inr βy) hx hβx hy hβy
    (isMultiple_carried_complexSigns βy.2.1 βx.2.1 (hς.eq_given ⟨βy, rfl⟩ ⟨βx, rfl⟩)) hs hsf hsg t
  refine h7.trans (Eq.congr_right ?_)
  rw [borderParity, ← pow_mul, mul_comm β.m, add_comm f.m]
  ring

/-- The sign of a trajectory, if the signs of its ends are known. -/
private theorem isGluingSign_iff
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {ρ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {ς : ℝ → unitInterval → D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) (ς δ 1))
    {x y : D.Point} {g g' : D.turns}
    (hρ : ∀ δ, IsMultiple 1 (D.lines (-1) (by norm_num) (D.pointTerm (g' • y).1)
      (D.pointTerm (g • x).1)) ρ (ς δ 0 (.inl (g' • y)) (.inl (g • x))))
    (hς' : ∀ δ, ∃ K, OrientsMoving K (fun z => D.lines (-1) (by norm_num)
      (PointLabel.moved δ z (.inl (g' • y))) (PointLabel.moved δ z (.inl (g • x)))) fun z =>
        ς δ z (.inl (g' • y)) (.inl (g • x)))
    {f f' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf' : f'.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation y.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) {m m' : ℤ}
    (hm : HasPointSign hT U (fun δ => ς δ 1) x f m)
    (hm' : HasPointSign hT U (fun δ => ς δ 1) y f' m')
    {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    (h₀ : TendsToPoint D.frame atBot γ (g • x).1) (h₁ : TendsToPoint D.frame atTop γ (g' • y).1)
    {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    {s : ℤ} (hs : D.HasLineSign ρ γ β s) (t : ℤ) :
    IsGluingSign D.isLocalFrameOn D.field D.perturbation γ β
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹))
      (f'.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g'.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g'.1 y : ℂ)⁻¹)) t ↔
      t = borderParity f ^ β.m * (m * m' * s) := by
  have k := isFraming_endOperator_gauge D.contMDiff_field D.field_ne_zero D.isTame
    (coe_mem_gaugeGroup g) x.2.1 hf
  have k' := isFraming_endOperator_gauge D.contMDiff_field D.field_ne_zero D.isTame
    (coe_mem_gaugeGroup g') y.2.1 hf'
  obtain ⟨_, _, K, N, _, B, h, hgap⟩ := exists_areSwitchedTerms_gap D.contMDiff_field
    D.field_ne_zero D.isTame hγ (hD.1 _ (g • x).2) (hD.1 _ (g' • y).2) h₀ h₁
  have h3 := eventually_isSigned_of_hasLineSign hD hγ h₀ h₁ hβ h hs
  obtain ⟨γ', hγ', e₀, e₁, rfl⟩ : ∃ γ' : EReal → BlownUp D.Slice,
    (fun a => EReal.rec (g • x).1 γ (g' • y).1 a) = γ' ∧ γ' ⊥ = (g • x).1 ∧ γ' ⊤ = (g' • y).1 ∧
      (fun t : ℝ => γ' t) = γ := ⟨_, rfl, rfl, rfl, rfl⟩
  rw [hγ'] at h
  clear hγ'
  have h4 := (((eventually_isGluingSign hD h hgap e₀ e₁ hβ k k').and h3).and
    (((eventually_exists_complexTerm h ⊥).and (eventually_exists_complexTerm h ⊤)).and
      self_mem_nhdsWithin)).filter_mono hU
  have h5 := hm g h (fun t => EReal.add_bot _) e₀
  have h6 := hm' g' h (fun t => EReal.coe_add_top t) e₁
  obtain ⟨δ, ⟨⟨h2, h3⟩, ⟨⟨βx, hβx⟩, βy, hβy⟩, hδ⟩, h5, h6⟩ := (h4.and (h5.and h6)).exists
  exact h2 hδ (hς δ) hβx hβy (h3 hδ (hς' δ) (hρ δ)) (h5 hδ βx hβx) (h6 hδ βy hβy) t

/-- The signs `ρ` of borders over the cylinder are the official signs of trajectories for the
orientations `d` of the critical points, up to the signs `μ` of the classes. -/
def GivesSigns (ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation)
    (μ : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ) : Prop :=
  ∀ {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} {x y : D.Point} {g : D.turns},
    IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ →
    TendsToPoint D.frame atBot γ x.1 → TendsToPoint D.frame atTop γ y.1 →
    x.1 = d.representative a →
    y.1 = (d.representative b).gauge (e := D.frame) D.isLocalFrameOn D.field
      (fun y => (g.1 y : ℂ)) →
    ∀ {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
      β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) →
      ∀ {s : ℤ}, D.HasLineSign (ρ (.inl y) (.inl x)) γ β s → ∀ t : ℤ,
        IsGluingSign D.isLocalFrameOn D.field D.perturbation γ β (d.framing a)
          ((d.framing b).transport
            (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
            (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) t ↔
          t = borderParity (d.framing a) ^ β.m * (μ a * μ b * s)

private theorem givesSigns_of_hasPointSign
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {ς : ℝ → unitInterval → D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) (ς δ 1))
    (hρ : ∀ δ (s t : D.PointLabel),
      IsMultiple 1 (D.lines (-1) (by norm_num) s.term t.term) (ρ s t) (ς δ 0 s t))
    (hς' : ∀ δ (s t : D.PointLabel), ∃ K, OrientsMoving K
      (fun z => D.lines (-1) (by norm_num) (s.moved δ z) (t.moved δ z)) fun z => ς δ z s t)
    {d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation}
    {μ : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ}
    {p : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → D.Point}
    (hp : ∀ a, d.representative a = (p a).1)
    (hμ : ∀ a, HasPointSign hT U (fun δ => ς δ 1) (p a) (d.framing a) (μ a)) :
    GivesSigns ρ d μ := by
  intro a b γ x y g hγ h₀ h₁ hx hy β hβ s hs t
  obtain rfl : (1 : D.turns) • p a = x :=
    (one_smul _ _).trans (Subtype.ext ((hp a).symm.trans hx.symm))
  obtain rfl : g • p b = y := Subtype.ext (hy.trans (by rw [hp]; rfl)).symm
  have h5 := (d.isOrientation a).2
  have h6 := (d.isOrientation b).2
  rw [hp] at h5 h6
  have h1 := isGluingSign_iff (g := 1) (g' := g) hD hU hς
    (fun δ => hρ δ (.inl (g • p b)) (.inl ((1 : D.turns) • p a)))
    (fun δ => hς' δ (.inl (g • p b)) (.inl ((1 : D.turns) • p a))) h5 h6 (hμ a) (hμ b) hγ h₀ h₁
      hβ hs t
  rwa [transport_one] at h1

section Reversed

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {P : X → X} {V : Submodule ℝ X} {Q : Set (X → ℝ)}

/-- The border with a further unknown which has to vanish, and with the opposite orientation. -/
private def reversed (f : Border X X) : Border X X :=
  (stabilise f 1).negRow ⟨f.n, by rw [(stabilise_level f 1).2]; exact Nat.lt_succ_self _⟩

variable (hQ : ∀ q ∈ Q, (fun u => -q u) ∈ Q) (h0 : (fun _ => 0) ∈ Q) {f : Border X X}
  (hf : f.IsFraming P V V Q)

include hQ h0 hf

private theorem isFraming_reversed : (reversed f).IsFraming P V V Q :=
  (isFraming_stabilise h0 hf 1).negRow hQ _

private theorem relSign_reversed (hP : IsLinearMap ℝ fun v : V => P v) :
    SingularInstanton.relSign P V V Q (reversed f) f = -1 := by
  have h1 := isFraming_stabilise h0 hf 1
  rw [← relSign_trans hP (isFraming_reversed hQ h0 hf) h1 hf, relSign_stabilise hP h0 hf, mul_one]
  exact SingularInstanton.relSign_negRow h1 hQ V.zero_mem V.zero_mem hP.map_zero _

end Reversed

/-- The negatives of values of paths are such values. -/
theorem neg_mem_evalForms (q : ExtendedPath D.Slice → ℝ) (hq : q ∈ evalForms D.Slice) :
    (fun u => -q u) ∈ evalForms D.Slice :=
  (neg_one_smul ℝ q ▸ smul_mem_evalForms (-1) q hq : -q ∈ evalForms D.Slice)

/-- Zero is a value of paths. -/
theorem zero_mem_evalForms : (fun _ => 0) ∈ evalForms D.Slice := by
  obtain ⟨y⟩ : Nonempty D.Slice := inferInstance
  exact ⟨(0, y), 0, 0, 0, by simp⟩

/-- **The signs of two orientations of a critical point** differ by their relative sign. -/
theorem HasPointSign.mul_eq_relSign
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {τ : D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) {x : D.Point}
    {f f' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf' : f'.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) {m m' : ℤ}
    (hm : HasPointSign hT U ς x f m) (hm' : HasPointSign hT U ς x f' m') :
    m' * m = SingularInstanton.relSign (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) f' f := by
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero
    D.isTame hT ((1 : D.turns) • x).2.1
  have h2 := hm 1 h (a := ⊥) (fun t => EReal.add_bot _) rfl
  have h3 := hm' 1 h (a := ⊥) (fun t => EReal.add_bot _) rfl
  rw [transport_one] at h2 h3
  have h4 := ((eventually_realises_cylinderOperator h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply).and (eventually_moved_one_eq hD h (a := ⊥) rfl)).and
      ((eventually_exists_complexTerm h ⊥).and self_mem_nhdsWithin)
  obtain ⟨δ, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨β, hβ⟩, hδ⟩ := ((h2.and h3).and (hU h4)).exists
  have h6 := areSigns_carried (isInvertible_line_moved hD δ 1) (hς δ)
  have h7 (l : Filter ℝ) : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  have h8 := (h4 hδ 0 ⊥).2
  rw [switchedOperator_zero_bot] at h8
  rw [one_smul] at h8
  exact (h2 hδ β hβ).mul_eq_relSign (h4 hδ 0 ⊥).1 h8
    (h6.orients (.inl ((1 : D.turns) • x)) (.inr β)) (cylinderOperator_mem
      (tendsto_coe_add_atTop EReal.zero_ne_bot) (h7 _) (tendsto_coe_add_atBot EReal.zero_ne_top)
        (h7 _) h5 hβ) hf hf' (h3 hδ β hβ)

/-- **The official signs of trajectories** are those of their borders for signs in normal form, up
to one sign for each class of critical points.  With other framings of the same critical points the
signs of the classes change by the relative signs of the framings. -/
theorem exists_isGluingSign_point_relSign
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {d d' : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation}
    (h : d'.representative = d.representative)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) :
    ∃ μ μ' : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ,
      GivesSigns ρ d μ ∧ GivesSigns ρ d' μ' ∧ ∀ a, μ a * μ a = 1 ∧ μ' a * μ' a = 1 ∧
        μ' a * μ a = SingularInstanton.relSign
          (endOperator D.isLocalFrameOn D.field D.perturbation (d.representative a))
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) (d'.framing a)
          (d.framing a) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  choose ς h1 h2 h3 using exists_orientsMoving_point hD hρ
  have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  have hf (a) := (d'.isOrientation a).2
  rw [h] at hf
  let p (a) : D.Point := ⟨d.representative a, (d.isOrientation a).1.choose⟩
  choose μ hμ h4 using fun a => exists_pointSign hD hT hU (fun δ => h1 δ 1) (p a)
    (d.isOrientation a).2
  choose μ' hμ' h5 using fun a => exists_pointSign hD hT hU (fun δ => h1 δ 1) (p a) (hf a)
  exact ⟨μ, μ', givesSigns_of_hasPointSign hD hU (fun δ => h1 δ 1) h2 h3 (p := p) (fun a => rfl) h4,
    givesSigns_of_hasPointSign hD hU (fun δ => h1 δ 1) h2 h3 (p := p) (congrFun h) h5, fun a =>
      ⟨hμ a, hμ' a, HasPointSign.mul_eq_relSign hD hU (fun δ => h1 δ 1) (x := p a)
        (d.isOrientation a).2 (hf a) (h4 a) (h5 a)⟩⟩

/-- **The official signs of trajectories** are those of their borders for signs in normal form, up
to one sign for each class of critical points. -/
theorem exists_isGluingSign_point
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) :
    ∃ μ : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ,
      (∀ a, μ a * μ a = 1) ∧ GivesSigns ρ d μ := by
  obtain ⟨μ, _, h, -, hμ⟩ :=
    exists_isGluingSign_point_relSign hD (d := d) (d' := d) rfl hρ
  exact ⟨μ, fun a => (hμ a).1, h⟩

/-- The operator that orients a critical point is linear. -/
theorem isLinearMap_endOperator (hT : SolvableOperator (freeOperator hn)) (x : D.Point) :
    IsLinearMap ℝ fun v : slowPaths D.Slice 0 =>
      endOperator D.isLocalFrameOn D.field D.perturbation x.1 v := by
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero
    D.isTame hT x.2.1
  have h1 := (switchedOperator_eq_iff (δ := 0) h.haveOperators_zero h.haveOperators_one 0 ⊥).1
  rwa [switchedOperator_zero_bot] at h1

/-- **Both signs** are signs of orientations of a critical point. -/
private theorem exists_hasPointSign
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hT : SolvableOperator (freeOperator hn)) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {τ : D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) (x : D.Point) {m : ℤ} (hm : m * m = 1) :
    ∃ f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) ∧ HasPointSign hT U ς x f m := by
  obtain ⟨f, hf⟩ : ∃ f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) := by
    by_cases h0 : x.1.radius = 0
    · exact exists_isFraming_endOperator_reducible D.contMDiff_field D.field_ne_zero D.isTame
        (hD.1 _ x.2) h0
    · exact exists_isFraming_endOperator (hD.1 _ x.2) h0
  have hg := isFraming_reversed (V := slowPaths D.Slice 0) neg_mem_evalForms zero_mem_evalForms hf
  obtain ⟨a, ha, hfa⟩ := exists_pointSign hD hT hU hς x hf
  obtain ⟨b, hb, hgb⟩ := exists_pointSign hD hT hU hς x hg
  have h1 : b * a = -1 := (hfa.mul_eq_relSign hD hU hς hf hg hgb).trans
    (relSign_reversed neg_mem_evalForms zero_mem_evalForms hf (isLinearMap_endOperator hT x))
  rcases mul_self_eq_mul_self_iff.1 (hm.trans ha.symm) with rfl | rfl
  · exact ⟨f, hf, hfa⟩
  · obtain rfl : b = -a := by linear_combination a * h1 - b * ha
    exact ⟨_, hg, hgb⟩

/-- **Orientations with given signs.**  The critical points can be oriented so that the signs of the
classes of critical points are given ones. -/
theorem exists_orientationData
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ)
    {r : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → BlownUp D.Slice}
    (hr : ∀ a, MonopoleFloer.CriticalClass.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation a
      (r a))
    {μ : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ}
    (hμ : ∀ a, μ a * μ a = 1) :
    ∃ d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation,
      d.representative = r ∧ GivesSigns ρ d μ := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  choose ς h1 h2 h3 using exists_orientsMoving_point hD hρ
  have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  choose f hf h4 using fun a => exists_hasPointSign hD hT hU (fun δ => h1 δ 1)
    ⟨r a, (hr a).choose⟩ (hμ a)
  let d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation :=
    ⟨D.contMDiff_field, D.field_ne_zero, r, hr, fun a => .ofFraming (hf a)⟩
  let p (a) : D.Point := ⟨r a, (hr a).choose⟩
  refine ⟨d, rfl, givesSigns_of_hasPointSign (hT := hT) hD hU (fun δ => h1 δ 1) h2 h3 (p := p)
    (fun a => rfl) fun a => ?_⟩
  have h5 := (d.isOrientation a).2
  obtain ⟨m, -, h6⟩ := exists_pointSign hD hT hU (fun δ => h1 δ 1) (p a) h5
  have h7 := ((h4 a).mul_eq_relSign hD hU (fun δ => h1 δ 1) (hf a) h5 h6).trans
    (relSign_framing_ofFraming (U0 := slowPaths D.Slice 0) (T0 := slowPaths D.Slice 0)
      (isLinearMap_endOperator hT (p a)) (hf a))
  rwa [Int.eq_of_mul_eq_one h7] at h6

end FurtherProofs.MonopoleKnot.SliceDatum
