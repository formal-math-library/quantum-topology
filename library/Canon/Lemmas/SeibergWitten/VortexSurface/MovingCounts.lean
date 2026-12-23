/-
The solutions on a moving cylinder are those for a path of perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LineSequences
import Canon.Lemmas.MonopoleFloer.Signs.StillNumbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.FieldTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLineEquations

/-!
# Counts on moving cylinders

If only the one-forms move, then a moving cylinder is the still one, and its equations are those for
a path of perturbations of the slice. So the solutions on the moving cylinder of a line are counted
by maps of the still cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsSmallChange.isCountMap`: moving cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.CurveEquations.exists_isLineSequence`: **the equations for
  a line** that follows a curve.
-/

open Filter Manifold MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle SpincBundle.Continuation

/-- Small changes of a line are its perturbations. -/
theorem SliceDatum.smallChange_eq {D : SliceDatum} {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {Q : TameFamily D.isLocalFrameOn D.field H} {ε : H × H}
    {w θ : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
    {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : ∀ x, q x = ((w (-S), 0) : MonopoleFloer.Field D.Slice) + Q.map ε.1 x)
    (hq' : ∀ x, q' x = ((w S, 0) : MonopoleFloer.Field D.Slice) + Q.map ε.2 x) (t : ℝ)
    (x : MonopoleFloer.Field D.Slice) :
    smallChange Q w θ S ε t x = DataPath.linePerturbation w θ S q q' t x := by
  rw [DataPath.linePerturbation, smallChange, hq, hq', add_sub_cancel_left, add_sub_cancel_left,
    map_add, map_smul, map_smul]
  rfl

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

section Ends

variable {ξ : ℝ → Y → Fin 3 → ℝ} (hξ : IsSmoothFunctionFamily ξ) {t t' : ℝ} (L : TimeLine t t')
  (X X' : (P.datum s).LabelledDatum lab a)

/-- The ends of the moving cylinder of the one-forms with the primitives `ξ`. -/
abbrev exactEnds : (P.still s).Continuation X.counted X'.counted :=
  (((P.exactPath s hξ).toLine L).change (P.onPath hξ t X.toChange)
    (P.onPath hξ t' X'.toChange)).ends

theorem hasTimes_exactEnds : HasTimes (exactEnds hξ L X X') (L.bound + 20) (L.bound + 20) where
  map_inl {p} _ := Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = p.1 - (L.bound + 20) by ring) rfl
  map_inr {p} _ := Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20) by ring) rfl

variable {hξ L X X'} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H} {ε : H × H}
  {θ : ℝ → Y → Fin 3 → ℝ}

/-- **Moving cylinders.** The solutions on the moving cylinder are those for the perturbations of a
line on the still cylinder. -/
theorem IsSmallChange.isCountMap {F : ((P.exactPath s hξ).line L).Family Unit}
    (hF : IsSmallChange (P.exactPath s hξ) L Q ε θ F) (hθ : IsSmoothFunctionFamily θ)
    (hθ0 : ∀ t, L.bound + 21 ≤ |t| → θ t = 0)
    (hX : ∀ x : MonopoleFloer.Field (P.datum s).Slice, X.perturbation x =
      ((exactForm (P.datum s).isLocalFrameOn (ξ t), 0) : MonopoleFloer.Field (P.datum s).Slice) +
        Q.map ε.1 x)
    (hX' : ∀ x : MonopoleFloer.Field (P.datum s).Slice, X'.perturbation x =
      ((exactForm (P.datum s).isLocalFrameOn (ξ t'), 0) : MonopoleFloer.Field (P.datum s).Slice) +
        Q.map ε.2 x)
    (hFc : F.IsCylindrical (exactEnds hξ L X X'))
    (hr : ∀ x, (F.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (Ends.toEnd (exactEnds hξ L X X')) x} 0) {η : ℤˣ}
    (hη : (exactEnds hξ L X X').IsComplexSign η) (b : (ℝ → MonopoleFloer.Field Y) → ℝ) :
    IsCountMap X X' (linePerturbation
        (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (ξ (L.toFun t))) θ (L.bound + 21)
          X.perturbation X'.perturbation) b
      (η • mapOfMatrix ((exactEnds hξ L X X').clockEntries hFc (fun _ => ())
        fun v => b ((P.datum s).pathEquiv.symm v).2)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set w : ℝ → Y → Fin 3 → ℝ := fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (ξ (L.toFun t))
  have hw : IsSmoothFunctionFamily w := (P.exactPath s hξ).contMDiff_form.comp
    ((L.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h0 := L.one_le_bound
  have hwS {τ : ℝ} (hτ : τ ≤ -(L.bound + 21)) : L.toFun τ = t := L.eq_left τ (by linarith)
  have hwS' {τ : ℝ} (hτ : L.bound + 21 ≤ τ) : L.toFun τ = t' := L.eq_right τ (by linarith)
  have hp := isWeightedPath_linePerturbation (X := X) (X' := X') hw hθ (S := L.bound + 21)
    (by linarith) (fun τ hτ => by simp only [w, hwS hτ, hwS le_rfl])
    (fun τ hτ => by simp only [w, hwS' hτ, hwS' le_rfl]) hθ0
  have hV := hasTimes_exactEnds hξ L X X'
  obtain ⟨F', hF', hFp, -⟩ := hV.exists_isEquationOf_lineMap (L := Unit) hp hp (φ := fun _ => 0)
    contDiff_const (w := fun _ _ _ => 0) contMDiff_const (C := 0) fun _ _ _ => rfl
  set p := linePerturbation w θ (L.bound + 21) X.perturbation X'.perturbation
  have hF'p : IsEquationOf F' () p := by
    have h1 : (fun t x => (1 - (0 : ℝ)) • p t x + (0 : ℝ) • p t x + (0, 0)) = p := by
      funext t x
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact add_zero _
    exact h1 ▸ hFp ()
  have hFF (v) (hv : (P.still s).theory.IsField v) : F.term () v = F'.term () v := by
    refine (hF.term_eq v hv).trans ((congrArg (fun z => (P.datum s).pathEquiv (0, z))
      (funext fun τ => ?_)).trans (hF'p.term_eq v).symm)
    exact SliceDatum.smallChange_eq (D := P.datum s) (Q := Q) (w := w) (θ := θ) (S := L.bound + 21)
      (q := X.perturbation) (q' := X'.perturbation)
      (fun x => by simp only [w, hwS le_rfl]; exact hX x)
      (fun x => by simp only [w, hwS' le_rfl]; exact hX' x) τ _
  have hm : F'.metric = F.metric := funext fun _ => hF'p.metric_eq_one.trans hF.metric_eq_one.symm
  refine ⟨_, _, exactEnds hξ L X X', F', hF'.toIsCylindrical, η, hV, hη, hF'p, fun x => ?_, ?_⟩
  · exact (exactEnds hξ L X X').isRegularTo_of_term_eq isRegular_slices hFc.hasEnds
      (S := P.still s) ((P.still s).theory.isCondition_of_subsingleton _) hm
        (fun _ v hv => (hFF v hv).symm) (hr x)
  · refine congrArg (fun M => η • mapOfMatrix M) (funext fun g => funext fun g' => ?_)
    exact η.isUnit.mul_left_cancel (hV.smul_clockEntries_eq hV hη hη hFc hF'.toIsCylindrical
      hF.metric_eq_one hF'p.metric_eq_one hFF (fun _ _ => rfl) g g')

end Ends

section Line

variable {κ Q : Type*} {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ}
  {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ} {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ}
  {r R E₀ h ε E C v α v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  {L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q}
  {X : ℕ → (P.datum s).LabelledDatum lab a}

/-- **The equations for a line** that follows a curve are those for a sequence of paths of
perturbations. -/
theorem CurveEquations.exists_isLineSequence (S : CurveEquations L X)
    (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (P.datum s).isLocalFrameOn ξ₁)) :
    ∃ p, IsLineSequence S.early X (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (L.primitive t))
        (L.time + 22) p ∧ ∀ n {η₀ : ℤˣ}, (curveEnds L (S.early n) (X n)).IsComplexSign η₀ → ∀ b,
      IsCountMap (S.early n) (X n) (p n) b (η₀ • mapOfMatrix ((curveEnds L (S.early n)
        (X n)).clockEntries (S.isRegularOver n).hasRegularEnds.toIsCylindrical (fun _ => ())
          fun v => b (((curvePath L).datum 0).pathEquiv.symm v).2)) := by
  obtain ⟨H, _, _, _, Q, e, θ, he, hQ, hθ, hθ0, hF⟩ := S.exists_isSmallChange
  have h1 : L.primitive (-(L.time + 22)) = L.primitive (-L.time) := L.eq_left (by linarith)
  have h2 : L.primitive (L.time + 22) = ξ₁ := L.eq_right (by linarith)
  refine ⟨fun n => linePerturbation (fun t => exactForm (Y := Y) (P.isLocalFrameOn s)
    (L.primitive t)) (θ n) (L.time + 22) (S.early n).perturbation (X n).perturbation,
    ⟨?_, ?_, θ, hθ, hθ0, fun _ _ _ => rfl⟩, fun n η₀ hη b => ?_⟩
  · simp only [h1]
    exact S.tendsToForm
  · simp only [h2]
    exact hX
  · have h3 : (fun t => exactForm (Y := Y) (P.isLocalFrameOn s)
        (L.primitive ((curveTime L).toFun t))) =
      fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (L.primitive t) := form_curveTime L
    have h4 := (hF n).isCountMap (X := S.early n) (X' := X n) (hθ n).1
      (fun t ht => (hθ n).2 t ((bound_curveTime L).symm.trans_le ht))
      (fun x => ?_) (fun x => ?_) (S.isRegularOver n).hasRegularEnds.toIsCylindrical
      (fun x z hz L hL hLf hi => (S.isRegularOver n).isRegularTo x z ⟨hz.1, hz.2, by simp⟩ L hL hLf
        (hi.trans zero_le_one)) hη b
    · rw [h3, bound_curveTime] at h4
      exact h4
    · rw [L.eq_left (by linarith)]
      exact (hQ n x).1
    · rw [L.eq_right (by linarith)]
      exact (hQ n x).2

end Line

end DataPath

end FurtherProofs.MonopoleKnot
