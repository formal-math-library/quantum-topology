/-
The mixed Hodge–Riemann property of a configuration from lines over a chart atlas.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.BundleSpace
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Tensor
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.PullbackClass
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.SplitBundleRelation

/-!
# Spaces of split bundles from lines

Let closed invariant two-forms on a chart atlas represent the generators of a configuration so
that the radical becomes exact and every generator of the cone is the class of a line, the
positive combinations of these classes being Kähler.  For natural tuples the projective bundles of
the direct sums of tensor products of these lines are then spaces of the split bundles.

* `HodgeRiemann.Configuration.classMap_natClass`: the classes of natural combinations.
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_lines`: the mixed property from lines.
-/

open Polynomial

noncomputable section

namespace HodgeRiemann

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The class of a combination of the generators of the cone. -/
theorem classMap_natClass {ι : Type} [Fintype ι] {d : ℕ} {B : ChartAtlas ι d} {m : c.Gen → Type}
    [∀ x, Fintype (m x)] (L : ∀ x, B.LineFamily (m x))
    {w : c.Gen → ι → (Fin d → ℂ) → Form d} (hw : ∀ g, w g ∈ B.closedTwoForms)
    (hcone : ∀ x, (ChartAtlas.classMap w hw (c.coneGen arr x) : ι → (Fin d → ℂ) → Form d) =
      (L x).curvature) (t : c.Gen → ℕ) :
    (ChartAtlas.classMap w hw (c.natClass arr t) : ι → (Fin d → ℂ) → Form d) =
      ∑ x, (t x : ℝ) • (L x).curvature := by
  simp only [natClass, map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
    hcone]

/-- The mixed Hodge–Riemann property from lines for the generators of the cone on a chart atlas
of the dimension of the configuration, given the sign of middle integrals of Kähler forms. -/
theorem IsValidWith.isMixedHR_of_lines (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint]
    (hsign : ∀ (ι : Type) [Fintype ι] (d m : ℕ) (Y : ChartAtlas ι d)
      (z a : ι → (Fin d → ℂ) → Form d), Y.IsKahler z → d = 2 * m → Y.IsGlobal a →
      a ∈ ChartAtlas.gr (2 * m) → ChartAtlas.extD a = 0 →
      (∀ σ x, Form.J d (a σ x) = a σ x) →
      (∃ β, Y.IsGlobal β ∧ ChartAtlas.extD β = z * a) → 0 ≤ (-1) ^ m * Y.integral (a * a))
    {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ} (hd : d = h.lefschetz.dim) {B : ChartAtlas ι d}
    {m : c.Gen → Type}
    [∀ x, Fintype (m x)] (L : ∀ x, B.LineFamily (m x))
    (hK : ∀ t : c.Gen → ℕ, (∀ x, 0 < t x) → B.IsKahler (∑ x, (t x : ℝ) • (L x).curvature))
    {w : c.Gen → ι → (Fin d → ℂ) → Form d}
    (hw : ∀ g, w g ∈ B.closedTwoForms) (hwJ : ∀ g σ z, Form.J _ (w g σ z) = w g σ z)
    (hcone : ∀ x, (ChartAtlas.classMap w hw (c.coneGen arr x) : ι → _ → Form _) =
      (L x).curvature)
    (hrad : ∀ f ∈ c.radical arr, ChartAtlas.classMap w hw f ∈ B.exactIdeal) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  classical
  subst hd
  refine h.isMixedHR_of_spaces hsign fun i j _ t ht => ?_
  let M : ∀ r : Fin (j + 1), B.LineFamily (∀ x, Fin (t r x) → m x) := fun r =>
    ChartAtlas.LineFamily.tensor L (t r)
  let F := ChartAtlas.LineFamily.splitFrame M
  have hz : F.lineClass ∈ F.step.closedTwoForms := F.lineClass_mem_closedTwoForms
  refine ⟨ι × Fin (j + 1), inferInstance, inferInstance, F.step,
    fun g => ChartAtlas.ProjectiveFrame.pullbackBase _ j (w g),
    fun g => F.pullbackBase_mem_closedTwoForms (hw g), F.lineClass, hz, fun g p y => ?_, ?_,
    fun r hr s hs => ?_, fun f hf => ?_, ?_⟩
  · simp only [ChartAtlas.ProjectiveFrame.pullbackBase_apply]
    rw [ChartAtlas.ProjectiveFrame.baseProjReal,
      Form.J_pullback, hwJ]
  · refine ChartAtlas.LineFamily.isKahler_lineClass_splitFrame M fun r => ?_
    rw [ChartAtlas.LineFamily.curvature_tensor]
    exact hK (t r) (ht r)
  · rw [F.classMap_pullbackBase hw,
      F.coe_pullbackClass, classMap_natClass L hw hcone, add_comm (r • F.lineClass)]
    exact F.isKahler_step (hK s hs) hr
  · rw [F.classMap_pullbackBase hw]
    exact F.pullbackClass_mem_exactIdeal (hrad f hf)
  · rw [map_prod]
    refine ChartAtlas.prod_mem_exactIdeal ?_
    obtain ⟨η, hη, hηd⟩ := ChartAtlas.LineFamily.exists_extD_eq_prod_lineClass_sub M
    refine ⟨η, hη, hηd.trans ?_⟩
    congr 2
    funext r
    rw [map_sub, Subalgebra.coe_sub, ChartAtlas.bundleMap_X, ChartAtlas.bundleMap_C,
      F.classMap_pullbackBase hw,
      F.coe_pullbackClass, classMap_natClass L hw hcone,
      ChartAtlas.LineFamily.curvature_tensor]

end Configuration

end HodgeRiemann
