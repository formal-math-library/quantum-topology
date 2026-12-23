/-
Orientations of monopoles by the linearised equations over a four-manifold.
-/
import Canon.Lemmas.Supplements.Monopole.FramingSigns
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.OverFourManifold.BoundedOrientation
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.OrientedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialTrajectories

/-!
# Orientations over a four-manifold

Let `X` be a four-manifold with one end, on which it is a cylinder over `Y`.  Two determinant lines
orient a monopole `α` on `Y`.  One belongs to the Seiberg-Witten equations over `X`, linearised at a
configuration with the limit `α`.  The other belongs to their linearisation where the spinor is
zero, on sections with a weight.  The orientations `Λ(α)` of `α` are the bijections between the
orientations of these lines.

The library orients a critical point by an operator over the cylinder, which is complex linear at
one end and the linearised equations at the other one.  For every `X` these orientations are the
elements of `Λ(α)`, and a trajectory compares them with the same sign.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.weightedOperator W δ`: the linearised equations
  where the spinor is zero, with the weight `δ`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.HomologyOrientation W δ`: the homology
  orientations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.PointOrientation W δ P v`: the orientations of the
  limit of the configuration `v`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isCylindrical_isAsymptotic`: there are such
  equations and configurations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_equiv_isTrajectorySign_iff`: **the sign of a
  trajectory** compares orientations over `X`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isSignOf_iff`: **the signs in the
  differential.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory UniformSpace MonopoleFloer
open AdditionalLemmas (hasFewestUnknowns_of_m_eq_zero)
open Supplements (OperatorOrientation)
open FurtherProofs.InstantonKnot
open SingularInstanton (relSign)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The signs of trajectories for orientations of their ends are signs in normal form. -/
private theorem exists_isTrajectorySign_iff (hD : D.IsRegular) {d : D.OrientationData}
    {σ₀ : D.LineSigns} (h : D.IsOfficialLine d σ₀) : ∃ e : ∀ x : D.Monopole,
      OperatorOrientation (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x.1))
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) ≃ ℤˣ,
      ∀ {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice} {k : ℕ} {t₀ : ℝ}
        {l : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {R b},
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z →
        SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
          (fun v => l (D.sectionEquiv v : Completion (SmoothSection D.pairs))) →
        D.IsGivenAt z t₀ l R b → ∀ {f g}
          (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation
            (blowUp D.frame x.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
              (evalForms D.Slice))
          (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation
            (blowUp D.frame y.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
              (evalForms D.Slice)) s,
          IsTrajectorySign D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) b
            f g s ↔ s = σ₀ (.inl y) (.inl x) R * (e x (.ofFraming hf) * e y (.ofFraming hg)) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  have hN (x : D.Monopole) := (hD.hasRegularLines.isNondegenerate x.2.toIsMonopole).2
  -- framings of all monopoles from those of their classes
  choose g hg hx using fun x : D.Monopole =>
    MonopoleFloer.CriticalClass.IsRepresentedBy.exists_gauge D.field_ne_zero
      (d.isOrientation x.toClass).1 x.isRepresentedBy
  let F (x : D.Monopole) := (d.framing x.toClass).transport
    (gaugePath (e := D.frame) D.isLocalFrameOn D.field (g x))
    (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g x y)⁻¹)
  have hF (x : D.Monopole) : (F x).IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation
      (blowUp D.frame x.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
        (evalForms D.Slice) := by
    rw [hx x]
    exact isFraming_endOperator_gauge D.contMDiff_field D.field_ne_zero D.isTame (hg x)
      (d.isOrientation x.toClass).1.1.1 (d.isOrientation x.toClass).2
  choose e he using fun x : D.Monopole => OperatorOrientation.exists_equiv_units
    (U0 := slowPaths D.Slice 0) (T0 := slowPaths D.Slice 0) (Q0 := evalForms D.Slice)
    (isLinearMap_endOperator hT ⟨_, x.2.isCriticalPoint⟩) neg_mem_evalForms zero_mem_evalForms
    (hF x)
  refine ⟨e, fun {x y z k t₀ l R b} hz hl hb {f f'} hf hf' s => ?_⟩
  have h0 := h.isGluingSign_iff hz (hg x) (hg y) (hx x) (hx y) hl hb
  have hs := isSmoothField_slice hz.smooth
  have h1 := tendsToPoint_blowUp D.isLocalFrameOn hs x.2.smooth x.2.spinor_ne_zero hz.tendsto_atBot
  have h2 := tendsToPoint_blowUp D.isLocalFrameOn hs y.2.smooth y.2.spinor_ne_zero hz.tendsto_atTop
  have h3 := isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hz x.2.1 y.2.1
    x.isRepresentedBy y.isRepresentedBy
  have h4 : Supplements.OrientsTrajectory D.isLocalFrameOn D.field D.perturbation
      (fun t => blowUp D.frame (z t)) b f f' := ⟨D.contMDiff_field, D.field_ne_zero, ⟨_, _, h3⟩,
    hb.isFraming, ⟨_, x.2.isCriticalPoint, h1, hf⟩, _, y.2.isCriticalPoint, h2, hf'⟩
  have h5 : relSign (pathOperator D.isLocalFrameOn D.field D.perturbation
      (fun t => blowUp D.frame (z t)) fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice)
        (evalForms D.Slice) b b = 1 :=
    SingularInstanton.relSign_self hb.isFraming (slowPaths D.Slice 0).zero_mem
      (slowPaths D.Slice 0).zero_mem (isLinearMap_pathOperator_trajectory D.contMDiff_field
        D.field_ne_zero D.isTame h3 (hN x) (hN y) h1 h2).map_zero
  have key {s : ℤ} (hs : Supplements.IsGluingSign D.isLocalFrameOn D.field D.perturbation
      (fun t => blowUp D.frame (z t)) b f f' s) :
      s = σ₀ (.inl y) (.inl x) R * (e x (.ofFraming hf) * e y (.ofFraming hf')) := by
    have k := (h0 _).2 rfl
    have k1 := mul_eq_relSign_of_isGluingSign D.contMDiff_field D.field_ne_zero D.isTame h3 (hN x)
      (hN y) h1 h2 hb.isFraming hf (hF x) hf' (hF y) hb.isFraming hs k
    rw [h5, hb.m_eq, add_zero, mul_zero, pow_zero, one_mul, one_mul] at k1
    exact (by rw [← mul_assoc, Int.isUnit_mul_self k.1, one_mul] :
      s = σ₀ (.inl y) (.inl x) R * (σ₀ (.inl y) (.inl x) R * s)).trans (congrArg _ (k1.trans
        (congrArg₂ _ (he x hf) (he y hf')).symm))
  rw [h4.isTrajectorySign_iff (hasFewestUnknowns_of_m_eq_zero hb.isFraming hb.m_eq)]
  obtain ⟨s₁, h6⟩ := MonopoleFloer.exists_isGluingSign D.contMDiff_field D.field_ne_zero D.isTame h3
    (hN x) (hN y) h1 h2 hb.isFraming hf hf'
  exact ⟨key, fun k => (k.trans (key h6).symm) ▸ h6⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **The linearised Seiberg-Witten equations** with gauge fixing where the spinor is zero, on the
products of sections with `exp (-δ t)` for the time `t` on the ends.  This operator is `P - δ Θ`,
with `P` the sum of `d* + d⁺` and of the Dirac operator, and `Θ` the symbol of `P` on the
differential of the time.

See more: kronheimer-mrowka-knots-sutures-excision p.5 -/
def weightedOperator (W : S.Ends N ε) (δ : ℝ) : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume :=
  S.pairs.diracOperator pairSymbol
    (T.weightTerm pairSymbol (W.isEndSystem.isExponent_signedTime.const_mul (-δ)))

/-- **The homology orientations** `Λ(X)`: the orientations of the determinant line of the operator
`P`, for a small weight `δ`.

See more: kronheimer-mrowka-knots-sutures-excision p.5 -/
abbrev HomologyOrientation (W : S.Ends N ε) (δ : ℝ) : Type _ :=
  BoundedOrientation (W.weightedOperator δ)

/-- **The orientations of a critical point** `α`, if the configuration `v` has the limit `α`: the
bijections from the homology orientations `Λ(X)` to the orientations `Λ(X; α)` of the linearised
equations at `v`.

See more: kronheimer-mrowka-knots-sutures-excision p.6 -/
abbrev PointOrientation (W : S.Ends N ε) (δ : ℝ) (P : S.Family Unit) (v : M → PairSpace) : Type _ :=
  W.HomologyOrientation δ ≃ BoundedOrientation ((P.problem fun _ _ => ()).fieldOperator ((), v))

/-- **The operator `P` is Fredholm** for small positive weights. -/
theorem eventually_isFredholm_weightedOperator [Finite κ] (W : S.Ends N ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (W.weightedOperator δ).IsFredholm := by
  obtain ⟨m, hm, h⟩ := S.isParallelSymbol_pairSymbol.exists_isFredholm_weightTerm
    isDiracSymbol_pairSymbol W.isEndSystem (F₁ := fun k => (N k).pairs)
    (fun k => by exact (W.toEnd k).isSliceBundle_pairs)
    (fun k => by exact (W.toEnd k).isSliceBundle_targets)
    (fun p => congrArg slicePair (pairSymbol_zero p))
    (fun k => (N k).isParallelSymbol_slicePairSymbol)
    (fun i p => cylinderSymbol_slicePairSymbol i.succ p) W.isEndSystem.isExponent_signedTime
    (c := fun _ => 1) (R := 3) (by norm_num) (fun _ => one_ne_zero)
    fun k p hp i => W.isEndSystem.frameDeriv_signedTime k hp i
  filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
  exact (h (-δ) (neg_ne_zero.2 hδ.1.ne') (by rw [abs_neg, abs_of_pos hδ.1]; exact hδ.2)).1

variable {D : SliceDatum}

/-- The linearised equations with the limit `x` at the only end. -/
private abbrev limitClass (W : S.Ends (fun _ : Unit => D) fun _ => 1) (G : T.Metric)
    (x : D.Monopole) : Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume) :=
  W.operators (fun _ => .inl x) G

/-- Signs over a four-manifold with one outgoing end which multiply with given signs over the
cylinder. -/
private theorem exists_signs (W : S.Ends (fun _ : Unit => D) fun _ => 1) (hD : D.IsRegular)
    {d : D.OrientationData} {σ₀ : D.LineSigns} (h : D.IsOfficialLine d σ₀) (G : T.Metric) :
    ∃ σ : D.Monopole → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume),
      (∀ x, Orients (W.limitClass G x) (σ x)) ∧ ∀ x y,
        IsGlueing atTop (W.piecesSwap ()) (W.limitClass G y) (D.lines (-1) (by norm_num)
          (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth)) (W.limitClass G x) ∧
        Multiplies atTop (W.piecesSwap ()) 1 (W.limitClass G y) (σ y) (D.lines (-1) (by norm_num)
          (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth)) (σ₀ (.inl y) (.inl x))
            (W.limitClass G x) (σ x) := by
  have hN : ∀ k : Unit, (fun _ : Unit => D) k |>.IsRegular := fun _ => hD
  let p : D.CriticalClass → ZMod 2 := fun a => ((d.framing a).n + (d.framing a).m : ℕ)
  have hp (ε : ℝ) (hε : ε * ε = 1) := D.hasParity_lines hD.hasRegularLines d (p := p)
    (fun _ => rfl) ε hε
  obtain ⟨c, hc⟩ := W.exists_hasParity hN (fun _ => d) (p := fun _ => p) fun _ _ => rfl
  obtain ⟨σ, hσ⟩ := W.exists_areCoherent hN (fun _ => d) (p := fun _ => p) (fun _ _ => rfl)
    (σ₀ := fun _ => endSigns 1 σ₀) (r := fun _ => (0 : ℕ))
    (fun k => SliceDatum.orients_endSigns h.isNormalLine (W.sign_mul_self k))
    (fun k t t' t'' => Filter.Frequently.of_forall fun b => SliceDatum.multiplies_endSigns
      h.isNormalLine (W.sign_mul_self k) hD (hp _ _) b t t' t'') (fun _ _ _ _ => rfl) hc
  refine ⟨fun x => σ (fun _ => .inl x) G, fun x => (hσ.orientsMoving _).orients G, fun x y => ?_⟩
  have h1 := ((W.hasEnds_isMoving hN).1 G).isGlueing (fun _ => .inl x) () (.inl y)
  have h2 := hσ.multiplies (fun _ => .inl x) () (.inl y) G
  have h3 := h1.multiplies_swap ((hσ.orientsMoving _).orients G) (hc _ G) (hp _ _ _ _) h2
  have e1 : update (fun _ : Unit => (.inl x : D.Label)) () (.inl y) = fun _ => .inl y :=
    funext fun _ => update_self ..
  have e2 : W.piecesSwap () = fun r => (W.pieces () r).swap :=
    funext fun r => W.isEndSystem.piecesSwap_eq PairSpace _ _ r
  have e3 : D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth) =
      D.lines 1 (W.sign_mul_self ()) (D.limitTerm x.2.smooth) (D.limitTerm y.2.smooth) :=
    SliceDatum.lines_of_neg _ _ rfl _ _
  rw [e1] at h1 h3
  rw [e2, e3]
  refine ⟨h1.swap, (congrArg (fun χ => Multiplies atTop _ χ _ _ _ _ _ _) ?_).mp
    (endSigns_one (σ := σ₀) (.inl x) (.inl y) ▸ h3)⟩
  rw [endSign, if_pos rfl, mul_comm (_ + _) (SliceDatum.Label.degree p _ + _), ← mul_assoc,
    neg_one_pow_mul_self, one_mul]
  simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- **Over every four-manifold with one end** there are equations which are cylindrical on the end,
and a configuration with each monopole as its limit. -/
theorem exists_isCylindrical_isAsymptotic (W : S.Ends (fun _ : Unit => D) fun _ => 1) :
    ∃ (P : S.Family Unit) (v : D.Monopole → M → PairSpace), P.IsCylindrical W ∧
      ∀ x, IsAsymptotic W.toEnd (v x) fun _ => x.1 := by
  obtain ⟨P, hP, -⟩ := W.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  choose v R hv h using fun x : D.Monopole => S.exists_isSmooth_eq (Φ := W.toEnd) W.isEndSystem
    (x := fun _ => x.1) fun _ => x.2.smooth
  exact ⟨P, v, hP.isCylindrical, fun x => ⟨hv x, fun k =>
    ⟨R x, 1, one_pos, End.isAsymptotic_of_eq (h x k) 1⟩⟩⟩

variable {P : S.Family Unit} {v : D.Monopole → M → PairSpace}
  {W : S.Ends (fun _ : Unit => D) fun _ => 1} (hP : P.IsCylindrical W)
  (hv : ∀ x, IsAsymptotic W.toEnd (v x) fun _ => x.1)

include hP hv

/-- The signs over the cylinder compare orientations over the four-manifold. -/
private theorem exists_joins_iff (hD : D.IsRegular) {d : D.OrientationData} {σ₀ : D.LineSigns}
    (h : D.IsOfficialLine d σ₀) : ∃ e : ∀ x : D.Monopole,
      BoundedOrientation ((P.problem fun _ _ => ()).fieldOperator ((), v x)) ≃ ℤˣ,
      ∀ {x y : D.Monopole} {q : ℕ} {R : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}, corner R ∈ D.lines (-1)
          (by norm_num) (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth) → R.IsInvertible →
            ∀ o o' s, Joins atTop (W.piecesSwap ()) R o o' s ↔
              s = σ₀ (.inl y) (.inl x) R * (e x o * e y o') := by
  obtain ⟨σ, hσ, h1⟩ := W.exists_signs hD h (hP.metricAt ())
  have h2 (x : D.Monopole) := (hv x).fieldOperator_mem_operators (B := fun _ => x) hP (l := ())
    (G := hP.metricAt ()) rfl
  choose e he using fun x => (hσ x).exists_equiv_units (h1 x x).1.whole (h2 x)
  exact ⟨e, fun {x y _ _} hR i o o' s => (h1 x y).1.joins_iff (h1 x y).2 (hσ y)
    (W.hull_operators _ _) hR i (h2 x) (h2 y) (he x) (he y) o o' s⟩

omit hP hv in
/-- Sets with two elements have two bijections. -/
private theorem exists_equiv_equiv {A B : Type*} (a : A ≃ ℤˣ) (b : B ≃ ℤˣ) :
    ∃ E : ℤˣ ≃ (A ≃ B), ∀ u o, b (E u o) = u * a o := by
  let f (u : ℤˣ) : A ≃ B := a.trans ((Equiv.mulLeft u).trans b.symm)
  have hf (u o) : b (f u o) = u * a o := by simp [f]
  refine ⟨.ofBijective f ⟨fun u u' h => ?_, fun φ => ?_⟩, hf⟩
  · have h1 := hf u (a.symm 1)
    rwa [h, hf, mul_left_inj, eq_comm] at h1
  · refine ⟨b (φ (a.symm 1)), Equiv.ext fun o => b.injective ?_⟩
    rw [hf]
    by_cases h : a o = 1
    · rw [h, mul_one, ← h, a.symm_apply_apply]
    · have h1 : a o = -1 := (Int.units_eq_one_or _).resolve_left h
      have h2 : b (φ o) ≠ b (φ (a.symm 1)) := fun h2 => h (by
        rw [φ.injective (b.injective h2), a.apply_symm_apply])
      rw [h1, mul_neg, mul_one]
      exact (Int.units_ne_iff_eq_neg.1 h2.symm) ▸ (neg_neg _)

/-- **The sign of a trajectory compares orientations over a four-manifold.**  The orientations of a
monopole `x` by its operator over the cylinder are the bijections `Λ(x)` from the homology
orientations `Λ(X)` to the orientations `Λ(X; x)`.  Let `z` be a trajectory from `x` to `y` which
the conditions `l` at one time orient.  It has the sign `s`, for framings `f` of `x` and `g` of `y`,
if and only if its linearised equations with these conditions, glued to those over `X`, take the
orientation of `x` to `s` times that of `y`. -/
theorem exists_equiv_isTrajectorySign_iff (hD : D.IsRegular)
    (hc : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c →
      IsNondegenerate D.isLocalFrameOn D.field D.perturbation c) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ Φ : ∀ x : D.Monopole, OperatorOrientation (endOperator D.isLocalFrameOn D.field
        D.perturbation (blowUp D.frame x.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
          (evalForms D.Slice) ≃ W.PointOrientation δ P (v x),
      ∀ {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice} {k : ℕ} {t₀ : ℝ}
        {l : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {R b},
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z →
        SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
          (fun v => l (D.sectionEquiv v : Completion (SmoothSection D.pairs))) →
        D.IsGivenAt z t₀ l R b → ∀ {f g}
          (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation
            (blowUp D.frame x.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
              (evalForms D.Slice))
          (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation
            (blowUp D.frame y.1)) (weightedPaths D.Slice) (weightedPaths D.Slice)
              (evalForms D.Slice)) s,
          IsTrajectorySign D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) b
            f g s ↔ ∀ o : W.HomologyOrientation δ, Joins atTop (W.piecesSwap ()) R
              (Φ x (.ofFraming hf) o) (Φ y (.ofFraming hg) o) s := by
  obtain ⟨d⟩ := nonempty_orientationData D.contMDiff_field D.field_ne_zero D.isTame hc
  obtain ⟨σ₀, h⟩ := SliceDatum.exists_isOfficialLine hD.hasRegularLines d
  obtain ⟨e₁, h₁⟩ := SliceDatum.exists_isTrajectorySign_iff hD h
  obtain ⟨e₂, h₂⟩ := exists_joins_iff hP hv hD h
  filter_upwards [W.eventually_isFredholm_weightedOperator] with δ hδ
  obtain ⟨a⟩ := BoundedOrientation.nonempty_equiv hδ
  choose E hE using fun x => exists_equiv_equiv a (e₂ x)
  refine ⟨fun x => (e₁ x).trans (E x), fun {x y z k t₀ l R b} hz hl hb {f g} hf hg s => ?_⟩
  have hN (x : D.Monopole) := hD.hasRegularLines.isNondegenerate x.2.toIsMonopole
  have h3 := SliceDatum.operator_mem_lines (hN x) (hN y) hz
  rw [← hb.corner_eq] at h3
  have key (o) : (e₂ x (E x (e₁ x (.ofFraming hf)) o) * e₂ y (E y (e₁ y (.ofFraming hg)) o) : ℤ) =
      e₁ x (.ofFraming hf) * e₁ y (.ofFraming hg) := by
    rw [hE, hE, Units.val_mul, Units.val_mul, mul_mul_mul_comm, ← Units.val_mul (a o),
      Int.units_mul_self, Units.val_one, mul_one]
  refine (h₁ hz hl hb hf hg s).trans ⟨fun h4 o => (h₂ h3 hb.isInvertible _ _ s).2 ?_, fun h4 => ?_⟩
  · exact h4.trans (congrArg _ (key o).symm)
  · exact ((h₂ h3 hb.isInvertible _ _ s).1 (h4 (a.symm 1))).trans (congrArg _ (key _))

/-- **The signs in the differential** compare orientations over a four-manifold.  Oriented critical
classes give each monopole `x` an element of `Λ(x)`.  The class of a trajectory `z` of index one
from `x` to `y` has the sign `s` if and only if the linearised equations along `z`, oriented by the
translations of time, take the element of `x` to `s` times that of `y`. -/
theorem exists_isSignOf_iff (hD : D.IsRegular) (d : D.OrientationData) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ o : ∀ x : D.Monopole, W.PointOrientation δ P (v x),
      ∀ {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice} {t : ℝ}
        (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z),
        D.flow x.1 y.1 = 1 → timeDeriv 1 z t ≠ 0 → ∀ s,
          d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
              β.m = 0) x.toClass y.toClass (unparametrisedOrbit D.isLocalFrameOn
                D.field fun τ => blowUp D.frame (z τ)) s ↔
          ∀ p : W.HomologyOrientation δ, Joins atTop (W.piecesSwap ())
            (D.velocityOperator hz.smooth t) (o x p) (o y p) s := by
  obtain ⟨σ₀, h⟩ := SliceDatum.exists_isOfficialLine hD.hasRegularLines d
  obtain ⟨e, he⟩ := exists_joins_iff hP hv hD h
  filter_upwards [W.eventually_isFredholm_weightedOperator] with δ hδ
  obtain ⟨a⟩ := BoundedOrientation.nonempty_equiv hδ
  refine ⟨fun x => a.trans (e x).symm, fun {x y z t} hz h1 ht s => ?_⟩
  have hN (x : D.Monopole) := hD.hasRegularLines.isNondegenerate x.2.toIsMonopole
  have h2 (p) := he (SliceDatum.operator_mem_lines (hN x) (hN y) hz)
    (SliceDatum.isInvertible_velocityOperator hz hD.hasRegularLines x.2 y.2 h1 ht)
      ((e x).symm (a p)) ((e y).symm (a p)) s
  simp only [Equiv.apply_symm_apply, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    mul_one] at h2
  exact (h.isSignOf_iff_velocityOperator hD.hasRegularLines hz h1 ht s).trans
    ⟨fun k p => (h2 p).2 k, fun k => (h2 (a.symm 1)).1 (k _)⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
