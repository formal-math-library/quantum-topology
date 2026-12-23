/-
All limits of operators over the cylinder have signs in normal form.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven

/-!
# Limits at points of the blow-up

The signs in normal form of the operators over a cylinder exist for all terms of order zero which
give invertible constant operators, and at which a point of the blow-up is recorded, so that gauge
transformations act freely.  They give signs for the critical points of all perturbations at once.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.turnTerm`: gauge transforms of terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.Limit`: the limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine`: signs in normal form for all limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.placed`: critical points as limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isLimitLine`: **signs in normal form exist**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.isPointLine`: they are signs for the critical
  points.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The gauge transformation `g` carries the term `β` along. -/
def turnTerm (g : D.turns) (β : D.ZeroTerm) : D.ZeroTerm := carriedTerm exists_carriesTerm g β

theorem continuous_turnTerm (g : D.turns) : Continuous (turnTerm g) :=
  (lipschitzWith_carriedTerm exists_carriesTerm g).continuous

theorem carriesTerm_turnTerm (g : D.turns) (β : D.ZeroTerm) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) β (turnTerm g β) :=
  carriesTerm_carriedTerm exists_carriesTerm g β

variable (D) in
/-- The limits of operators over the cylinder at points of the blow-up: all terms which give
invertible operators. -/
abbrev PlacedTerm : Type :=
  {x : BlownUp D.Slice × D.ZeroTerm // x.1.spinor ≠ 0 ∧ (D.line (.const ℝ x.2)).IsInvertible}

variable (D) in
/-- The limits of operators over the cylinder: terms at points, and complex linear terms. -/
abbrev Limit : Type := D.PlacedTerm ⊕ D.ComplexTerm

/-- The term of order zero of a limit. -/
def Limit.term : D.Limit → D.ZeroTerm := Sum.elim (fun x => x.1.2) fun β => β.1

private theorem spinor_gauge_ne_zero (g : D.turns) {c : BlownUp D.Slice} (hc : c.spinor ≠ 0) :
    (c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)).spinor ≠ 0 := fun h =>
  hc <| funext fun y => norm_eq_zero.1 <| (SeibergWitten.norm_spinorSMul (by
    simpa only [Fin.sum_univ_three] using SeibergWitten.sum_sq_direction D.isLocalFrameOn D.field
      (D.field_ne_zero y)) (g.1 y).norm_coe _).symm.trans (norm_eq_zero.2 (congrFun h y))

instance : MulAction D.turns D.PlacedTerm where
  smul g x := ⟨(x.1.1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ),
    turnTerm g x.1.2), spinor_gauge_ne_zero g x.2.1,
      isInvertible_line_of_carriesTerm g (carriesTerm_turnTerm g x.1.2) x.2.2⟩
  one_smul x := by
    have h := gaugeField_one (he := D.isLocalFrameOn) (u := D.field) (x.1.1.form, x.1.1.spinor)
    exact Subtype.ext (Prod.ext (BlownUp.ext (congrArg Prod.fst h) rfl (congrArg Prod.snd h))
      (carriedTerm_one exists_carriesTerm x.1.2))
  mul_smul g h x := by
    refine Subtype.ext (Prod.ext (Eq.trans ?_ (gauge_gauge_point D.field_ne_zero
      (coe_mem_gaugeGroup g) (coe_mem_gaugeGroup h) x.1.1).symm)
        (carriedTerm_mul exists_carriesTerm g h x.1.2))
    exact congrArg (fun k : D.Slice → ℂ => x.1.1.gauge (e := D.frame) D.isLocalFrameOn D.field k)
      (funext fun y => mul_comm (g.1 y : ℂ) (h.1 y))

theorem Limit.term_smul (g : D.turns) (s : D.Limit) : Limit.term (g • s) = turnTerm g s.term := by
  obtain x | β := s <;> rfl

theorem Limit.carriesTerm_smul (g : D.turns) (s : D.Limit) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) s.term
      (Limit.term (g • s)) :=
  term_smul g s ▸ carriesTerm_turnTerm g s.term

theorem Limit.isInvertible_line (s : D.Limit) : (D.line (.const ℝ s.term)).IsInvertible :=
  match s with
  | .inl x => x.2.2
  | .inr β => β.2.2

variable (D) in
/-- The signs `ρ` of all operators over the cylinder are in normal form. -/
abbrev IsLimitLine (ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) : Prop :=
  IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : D.Limit => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) ρ

/-- The normal form for an end of any sign. -/
private theorem exists_isNormalLine_limit (ε : ℝ) (hε : ε * ε = 1) :
    ∃ ρ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
      (fun s t : D.Limit => D.lines ε hε s.term t.term) D.jetTurns D.lpTurns (range .inr)
      (fun _ _ => complexSigns D.jetsI D.lpI) ρ := by
  refine MetricBundle.exists_isNormalLine (Ψ := D.metric.cylinderEnd ε hε)
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (A := D.jetsI) (A' := D.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI
    jetsI_comp_jetsI lpI_comp_lpI (𝓛 := D.Limit) (β := Limit.term)
    Limit.isInvertible_line (isLineAction ε hε Limit.carriesTerm_smul) (C := range .inr)
    (range_nonempty _) ?_ ?_ (fun g => turnJets_jetsI (D.constantTurn g))
    (fun g => turnLp_lpI (D.constantTurn g)) ?_
  · rintro g _ ⟨β, rfl⟩
    exact ⟨g • β, rfl⟩
  · rintro _ ⟨β, rfl⟩
    exact line_comp_jetsI β.2.1
  · rintro (c | β) hs g hg
    · have h1 : g = 1 := Subtype.ext <| funext fun y => Circle.ext <|
        congrFun (eq_one_of_gaugeField_eq (he := D.isLocalFrameOn) (u := D.field)
          (x := (c.1.1.form, c.1.1.spinor)) (coe_mem_gaugeGroup g) c.2.1
            (congrArg (fun c : D.PlacedTerm => (c.1.1.form, c.1.1.spinor))
              (Sum.inl_injective hg))) y
      rw [h1]
      exact ⟨map_one _, map_one _, one_smul _⟩
    · exact (hs ⟨β, rfl⟩).elim

variable (D) in
/-- **Signs in normal form exist** for all limits. -/
theorem exists_isLimitLine : ∃ ρ, D.IsLimitLine ρ :=
  exists_isNormalLine_limit (-1) (by norm_num)

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

private theorem spinor_ne_zero {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    c.spinor ≠ 0 := fun h => by simpa [h] using hc.2.2

/-- The critical points as limits. -/
def placed (c : D.Point) : D.PlacedTerm :=
  ⟨(c.1, D.pointTerm c.1), spinor_ne_zero c.2.1, isInvertible_line_point hD (.inl c)⟩

theorem placed_smul (g : D.turns) (c : D.Point) : placed hD (g • c) = g • placed hD c :=
  Subtype.ext (Prod.ext rfl ((carriesTerm_smul_point g (.inl c)).eq (carriesTerm_turnTerm g _)))

/-- Signs for all limits are signs for the critical points. -/
theorem IsLimitLine.isPointLine {ρ} (hρ : D.IsLimitLine ρ) :
    D.IsPointLine fun s t => ρ (Sum.map (placed hD) id s) (Sum.map (placed hD) id t) := by
  have h := hρ.comap (𝓛' := D.PointLabel) (m := Sum.map (placed hD) id) (C' := range .inr) ?_ ?_
  · have h1 (s : D.PointLabel) : Limit.term (Sum.map (placed hD) id s) = s.term := by
      obtain c | β := s <;> rfl
    simp only [h1] at h
    exact h
  · rintro g (c | β)
    · exact congrArg Sum.inl (placed_smul hD g c)
    · rfl
  · rintro _ ⟨β, rfl⟩
    exact ⟨β, rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
