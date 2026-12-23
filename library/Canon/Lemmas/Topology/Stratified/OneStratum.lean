/-
Euclidean spaces with one stratum as C⁰ stratified spaces.
-/
import Canon.Lemmas.Topology.UpperFinite
import Canon.Topology.Stratified.CZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Spaces with one stratum

The point, the line and the Euclidean spaces, each with one stratum, are `C⁰` stratified spaces.

## Main results

* `Topology.StratifiedSpace.oneStratum`, `Topology.isCZeroStratified_oneStratum_point`,
  `Topology.isCZeroStratified_oneStratum_euclidean`
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

/-- The space `X` over the one-point poset. -/
abbrev StratifiedSpace.oneStratum (X : Type) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] : StratifiedSpace.{0} where
  carrier := X
  poset := PUnit
  strat := ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩
  continuous_toUpperSet := continuous_const

open StratifiedSpace

/-- A space with one stratum embedded openly, in one stratum, into a `C⁰` space is `C⁰`. -/
theorem isCZeroStratified_oneStratum_of_isOpenEmbedding {X : Type} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {Y : StratifiedSpace.{0}} (hY : IsCZeroStratified Y)
    (f : X → Y.carrier) (hf : IsOpenEmbedding f) (q : Y.poset)
    (hq : ∀ x, Y.strat (f x) = WithUpper.toUpper q) : IsCZeroStratified (oneStratum X) :=
  .of_isOpenEmbedding
    (U := oneStratum X) ⟨⟨f, hf.continuous⟩, ⟨fun _ => WithUpper.toUpper q, continuous_const⟩, hq⟩
    ⟨⟨fun _ => q, fun _ _ _ => rfl⟩, fun {_ _} => iff_of_true le_rfl le_rfl⟩ hY hf fun _ => rfl

/-- The point. -/
theorem isCZeroStratified_oneStratum_point : IsCZeroStratified (oneStratum PUnit.{1}) := by
  have : CompactSpace StratifiedSpace.empty.{0}.carrier := inferInstanceAs (CompactSpace PEmpty)
  have : IsEmpty (WithUpper StratifiedSpace.empty.{0}.poset) := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty StratifiedSpace.empty.{0}.carrier := inferInstanceAs (IsEmpty PEmpty)
  exact isCZeroStratified_oneStratum_of_isOpenEmbedding (.openCone .empty) (fun _ => OpenCone.apex)
    (Homeomorph.homeomorphOfUnique PUnit.{1}
      (OpenCone StratifiedSpace.empty.{0}.carrier)).isOpenEmbedding
    (⊥ : WithBot PEmpty) fun _ => rfl

/-- The line, as the open leg of the cone on a point. -/
theorem isCZeroStratified_oneStratum_real : IsCZeroStratified (oneStratum ℝ) := by
  have : CompactSpace (oneStratum PUnit.{1}).carrier := inferInstanceAs (CompactSpace PUnit)
  have : Finite (WithUpper (oneStratum PUnit.{1}).poset) := inferInstanceAs (Finite PUnit)
  refine isCZeroStratified_oneStratum_of_isOpenEmbedding (Y := (oneStratum PUnit.{1}).openCone)
    (.openCone isCZeroStratified_oneStratum_point)
    (fun x : ℝ => OpenCone.mk (Real.toNNReal (Real.exp x)) PUnit.unit) ?_
    ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1})
    fun x => if_neg (Real.toNNReal_pos.2 (Real.exp_pos x)).ne'
  have h : IsOpenEmbedding fun x : ℝ => Real.toNNReal (Real.exp x) := by
    refine ⟨.of_comp (continuous_real_toNNReal.comp Real.continuous_exp) NNReal.continuous_coe ?_,
      ?_⟩
    · rw [show NNReal.toReal ∘ (fun x : ℝ => Real.toNNReal (Real.exp x)) = Real.exp from
        funext fun x => Real.coe_toNNReal _ (Real.exp_pos x).le]
      exact Real.exp_strictMono.isEmbedding_of_ordConnected
        (Real.range_exp ▸ Set.ordConnected_Ioi)
    · rw [show range (fun x : ℝ => Real.toNNReal (Real.exp x)) = Ioi 0 from Set.ext fun y =>
        ⟨fun ⟨x, hx⟩ => hx ▸ Real.toNNReal_pos.2 (Real.exp_pos x), fun hy =>
          ⟨Real.log y, by simp [Real.exp_log (NNReal.coe_pos.2 hy)]⟩⟩]
      exact isOpen_Ioi
  exact (OpenCone.homeomorphNNReal (X := PUnit.{1})).symm.isOpenEmbedding.comp h

/-- The spaces of tuples of real numbers. -/
theorem isCZeroStratified_oneStratum_pi (n : ℕ) : IsCZeroStratified (oneStratum (Fin n → ℝ)) := by
  induction n with
  | zero =>
    exact isCZeroStratified_oneStratum_of_isOpenEmbedding isCZeroStratified_oneStratum_point
      (fun _ => PUnit.unit)
      (Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) PUnit.{1}).isOpenEmbedding PUnit.unit fun _ => rfl
  | succ n ih =>
    have : ParacompactSpace ((oneStratum ℝ).carrier × (oneStratum (Fin n → ℝ)).carrier) :=
      inferInstanceAs (ParacompactSpace (ℝ × (Fin n → ℝ)))
    exact isCZeroStratified_oneStratum_of_isOpenEmbedding
      (.prod isCZeroStratified_oneStratum_real ih)
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).toHomeomorph.symm
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).toHomeomorph.symm.isOpenEmbedding
      (PUnit.unit, PUnit.unit) fun _ => rfl

/-- The Euclidean spaces. -/
theorem isCZeroStratified_oneStratum_euclidean (n : ℕ) :
    IsCZeroStratified (oneStratum (EuclideanSpace ℝ (Fin n))) :=
  isCZeroStratified_oneStratum_of_isOpenEmbedding (isCZeroStratified_oneStratum_pi n)
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenEmbedding PUnit.unit fun _ => rfl

end Topology
