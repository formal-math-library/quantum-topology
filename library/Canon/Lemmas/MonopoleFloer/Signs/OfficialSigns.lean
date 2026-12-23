/-
Signs of the generators of all data at once.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns

/-!
# Official signs for all data

The signs of the generators near a one-form are seen from the exact monopoles. They depend on signs
for the operators over the cylinder, which are chosen for each metric. We choose them for all data
at once, such that they do not see the perturbation. Then all data in a family of one-forms have the
same signs.

## Main definitions

* `FurtherProofs.MonopoleKnot.OfficialLines`: the choice for all data.
* `FurtherProofs.MonopoleKnot.OfficialLines.signs`: the signs of the generators.

## Main results

* `FurtherProofs.MonopoleKnot.exists_officialLines`: signs for one datum extend to all data.
* `FurtherProofs.MonopoleKnot.OfficialLines.signs_on`: families of one-forms.
-/

open Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot (BorderFunction)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Signs for the operators over the cylinder and for paths of their limits, for all data. They do
not see the perturbation. -/
structure OfficialLines where
  /-- The signs of the operators with given limits. -/
  line (D : SliceDatum) : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)
  /-- The signs of the paths of limits. -/
  path (D : SliceDatum) : D.LimitPath → ℤ
  isLimitLine (D : SliceDatum) : D.IsLimitLine (line D)
  isPathSign (D : SliceDatum) : SliceDatum.IsPathSign (line D) (path D)
  line_perturb (D : SliceDatum) {q} (hq : IsTame D.isLocalFrameOn D.field q) :
    line (D.perturb hq) = line D
  path_perturb (D : SliceDatum) {q} (hq : IsTame D.isLocalFrameOn D.field q) :
    path (D.perturb hq) = path D

/-- **Signs for all data** exist, and those for one datum are given. -/
theorem exists_officialLines (B : SliceDatum) {ρ κ} (hρ : B.IsLimitLine ρ)
    (hκ : SliceDatum.IsPathSign ρ κ) : ∃ O : OfficialLines, O.line B = ρ ∧ O.path B = κ := by
  classical
  let base (D : SliceDatum) : SliceDatum :=
    { D with
      perturbation := 0
      isTame := FramedSlice.isTame_zero (Y := ⟨D.Slice, D.frame, D.isLocalFrameOn⟩)
        D.contMDiff_field D.field_ne_zero
      allowed := univ
      gaugeField_mem := fun _ _ _ _ => trivial }
  have h1 (D : SliceDatum) : ∃ p : (D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)) × (D.LimitPath → ℤ), D.IsLimitLine p.1 ∧
        SliceDatum.IsPathSign p.1 p.2 := by
    obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
    obtain ⟨κ, hκ⟩ := SliceDatum.exists_isPathSign hρ
    exact ⟨⟨ρ, κ⟩, hρ, hκ⟩
  choose f hf using h1
  have h2 : ∃ f : ∀ D : SliceDatum, (D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)) × (D.LimitPath → ℤ), (∀ D, D.IsLimitLine (f D).1 ∧
        SliceDatum.IsPathSign (f D).1 (f D).2) ∧ f (base B) = (ρ, κ) := by
    refine ⟨Function.update f (base B) (ρ, κ), fun D => ?_, Function.update_self ..⟩
    obtain rfl | h := eq_or_ne D (base B)
    · rw [Function.update_self]
      exact ⟨hρ, hκ.mul_self, hκ.smul, hκ.eq_of_continuous⟩
    · rw [Function.update_of_ne h]
      exact hf D
  obtain ⟨f, hf, hfB⟩ := h2
  exact ⟨{
    line := fun D => (f (base D)).1
    path := fun D => (f (base D)).2
    isLimitLine := fun D => (hf (base D)).1
    isPathSign := fun D => ⟨(hf (base D)).2.mul_self, (hf (base D)).2.smul,
      (hf (base D)).2.eq_of_continuous⟩
    line_perturb := fun _ _ _ => rfl
    path_perturb := fun _ _ _ => rfl }, congrArg Prod.fst hfB, congrArg Prod.snd hfB⟩

namespace OfficialLines

variable {Λ : Type*} {A : Λ → ℝ} {a : ℝ}

/-- The signs of the generators of all data, seen from the exact monopoles within `r₁` of them. -/
def signs (O : OfficialLines) (r₁ : ℝ) (A : Λ → ℝ) (a : ℝ) : SignSystem A a := fun D _ X g μ =>
  ∃ v, D.perturbation = (fun _ => (v, 0)) ∧ X.HasSign (O.line D) (O.path D) r₁ v g μ

variable {O : OfficialLines} {r r₁ : ℝ} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {Q : DataPath Y} {w : V → Y → Fin 3 → ℝ}

/-- **The data of a family of one-forms** have the signs of the data with the same frame. -/
theorem signs_on {hw : Q.AreForms r w} {p : V} {X : (Q.datum r).LabelledDatum lab a}
    {g : X.toChange.datum.CriticalClass} {μ : ℤ}
    (h : X.HasSign (O.line (Q.datum r)) (O.path (Q.datum r)) r₁ (w p) g μ) :
    O.signs r₁ A a _ _ (X.on hw p) g μ := by
  have h1 : O.line (hw.toPath.datum p) = O.line (Q.datum r) :=
    O.line_perturb (Q.datum r) (hw.isTame p)
  have h2 : O.path (hw.toPath.datum p) = O.path (Q.datum r) :=
    O.path_perturb (Q.datum r) (hw.isTame p)
  refine ⟨w p, rfl, ?_⟩
  rw [h1, h2]
  obtain ⟨x, s, e, h3, h4, h5, h6, h7⟩ := h
  refine ⟨x, s, e, h3, h4, h5, ⟨h6.mul_self, h6.smul, h6.eq_one, fun s t => ?_⟩, h7⟩
  have h8 := h6.isMultiple s t
  obtain x | β := s <;> obtain y | γ := t <;> exact h8

end OfficialLines

end FurtherProofs.MonopoleKnot
