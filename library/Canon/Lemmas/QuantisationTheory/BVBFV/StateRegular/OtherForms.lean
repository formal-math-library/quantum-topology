/-
The factors of a graph other than the fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.GraphFields
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The factors other than the fields

## Main results

* `QuantisationTheory.BVBFV.exists_otherForms_eq`: they are regular factors at the points.
-/

open Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n K k : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {W : ResidualSpace P} {r : List ((Bool × ι × W.Res) × ℝ)} {c : Fin k → WordKind ι}
  {q : Fin k → ℕ} (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a)))
  {τ : Fin K → V.Monomial}
  {Γ : HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q β) →
    HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q β) ⊕
      Fin (fieldList W.gaugeData r c q β).length}

/-- The factors other than the fields are regular. -/
theorem exists_otherForms_eq (hΓ : IsGraph V W.gaugeData τ (fieldList W.gaugeData r c q β) Γ) :
    ∃ S : List (PointFactor n K (k + 0) P.M P.N), (∀ s ∈ S, s.IsRegular) ∧
      ∀ x y, otherForms (G := W.gaugeData) β Γ x y = S.map fun s =>
        (⟨s.degree, s.value W.gaugeData x y⟩ : HomForm (ConfigurationVector n K (k + 0))) := by
  classical
  have hc := boundaryCount_fieldList (G := W.gaugeData) (r := r) β
  have hpoint : ∀ (h : HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q β)) x
      (y : Fin (k + 0) → P.N),
      h.point x (y ∘ Fin.cast hc) = configurationPoint W.gaugeData.incl x y
        (Sum.map id (Fin.cast hc) h.vertex) ∧
      (h.pointDeriv (y ∘ Fin.cast hc)).comp (configurationCast n K hc.symm) =
        configurationPointDeriv W.gaugeData.incl y (Sum.map id (Fin.cast hc) h.vertex) := by
    intro h x y
    rcases h with g | g <;> exact ⟨rfl, rfl⟩
  have hslot : ∀ s ∈ otherSlots (G := W.gaugeData) β Γ,
      ∃ j : PointFactor n K (k + 0) P.M P.N, j.IsRegular ∧
      ∀ x (y : Fin (k + 0) → P.N), (slotHom Γ x (y ∘ Fin.cast hc) s).comp
        (configurationCast n K hc.symm) = ⟨j.degree, j.value W.gaugeData x y⟩ := by
    intro s hs
    simp only [otherSlots, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨v, -, rfl⟩ | ⟨h, -, rfl⟩
    · exact ⟨.point (Sum.inl v) (V.coeffDegree (τ v)) (V.coeff (τ v)), V.isSmooth (τ v),
        fun x y => rfl⟩
    rcases hΓh : Γ h with h' | a
    · refine ⟨.edge (Sum.map id (Fin.cast hc) h.vertex) (Sum.map id (Fin.cast hc) h'.vertex),
        fun e => ((hΓ.1 h h' hΓh).2).vertex_ne ?_, fun x y => ?_⟩
      · exact (Sum.map_injective.2 ⟨injective_id, Fin.cast_injective _⟩) e
      · show HomForm.comp (⟨insertionDegree (Γ h), insertionFormAt x _ h (Γ h)⟩ : HomForm _) _ = _
        rw [hΓh]
        have h1 := hpoint h x y
        have h2 := hpoint h' x y
        refine Eq.trans ?_ (congrArg₂ (fun (z : P.M × P.M)
          (L : ConfigurationVector n K (k + 0) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) =>
          (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin n]→L[ℝ] ℝ from W.gaugeData.eta z).compContinuousLinearMap L⟩ :
              HomForm (ConfigurationVector n K (k + 0))))
          (Prod.ext h1.1 h2.1 : (h.point x (y ∘ Fin.cast hc), h'.point x (y ∘ Fin.cast hc)) = _)
          (congrArg₂ ContinuousLinearMap.prod h1.2 h2.2))
        rfl
    · obtain ⟨p, f, hf, hfa⟩ := exists_residualForm_eq (G := W.gaugeData)
        (fun i => (W.chi i).2.1) (fun i => (W.chiDual i).2.1) a
      refine ⟨.point (Sum.map id (Fin.cast hc) h.vertex) p f, hf, fun x y => ?_⟩
      rw [slotHom_leaf hΓh (block_eq_none_of_isGraph hΓ h a hΓh), hfa]
      exact congrArg₂ (fun (z : P.M) (L : ConfigurationVector n K (k + 0) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) =>
        (⟨p, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
          f z).compContinuousLinearMap L⟩ : HomForm (ConfigurationVector n K (k + 0))))
        (hpoint h x y).1 (hpoint h x y).2
  choose j hj hjeq using hslot
  refine ⟨(otherSlots (G := W.gaugeData) β Γ).attach.map fun s => j s.1 s.2,
    fun s hs => ?_, fun x y => ?_⟩
  · obtain ⟨s', -, rfl⟩ := List.mem_map.1 hs
    exact hj _ _
  · rw [List.map_map]
    refine Eq.trans ?_ (List.map_congr_left fun s _ => hjeq s.1 s.2 x y)
    exact (List.attach_map_val (f := fun s => (slotHom Γ x (y ∘ Fin.cast hc) s).comp
      (configurationCast n K hc.symm))).symm

end QuantisationTheory.BVBFV

end
