/-
Systems of orientations with the absolute signs are canonical.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CanonicalAbsolute
import Canon.Lemmas.FurtherNotions.PlusHomology.OrientationChange

/-!
# Systems with the absolute signs are canonical

Systems of orientations that differ by signs of the generators are canonical together.  So when a
diagram has a canonical system, the systems with the absolute signs are canonical.

## Main results

* `RefinedNotions.SignedNaturality.isCanonicalOrientation_of_differBySigns`: signs of the generators.
* `RefinedNotions.SignedNaturality.isCanonicalOrientation_of_isAbsoluteFor`: the absolute signs.
-/

open HeegaardFloer FloerAnalysis StatementNotions FurtherNotions.PlusHomology

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Endomorphisms that differ by signs of the basis have the homology of Laurent polynomials
together. -/
theorem hasLaurentHomology_of_smul {B : Type*} {σ : (B → ℤ)ˣ} {δ δ' : Module.End ℤ (B →₀ ℤ)}
    {V : Set B} {R : (B → B) → ℤ → Prop} (hδ : ∀ v, δ' (σ • v) = σ • δ v)
    (hR : ∀ f k, R f k → ∀ b, (σ : B → ℤ) (f b) = (σ : B → ℤ) b) (h : HasLaurentHomology δ V R) :
    HasLaurentHomology δ' V R := by
  obtain ⟨e, he, hker, hU⟩ := h
  have hδ' := conj_symm hδ
  refine ⟨e ∘ₗ signCycles _ hδ', fun a => ?_, fun v => ?_, fun f k hf v w hw => ?_⟩
  · obtain ⟨v, rfl⟩ := he a
    exact ⟨signCycles _ hδ v, congrArg e (Subtype.ext (unit_smul_smul _ _))⟩
  · refine (hker _).trans ⟨fun hv => ?_, unit_smul_mem_map hδ'⟩
    rw [← unit_smul_smul σ (v : _ →₀ ℤ)]
    exact unit_smul_mem_map hδ hv
  · exact hU f k hf _ _ ((congrArg _ hw).trans ((unit_smul_mapDomain (s := 1) (fun t _ =>
      (hR f k hf t).trans (one_mul _).symm) v.2.2).trans (one_smul _ _)))

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}
  {o o' : D.Orientations}

/-- **Systems that differ by signs of the generators** are canonical together. -/
theorem isCanonicalOrientation_of_differBySigns (hD : 0 < D.genus)
    (h : D.IsCanonicalOrientation o s) {ε : D.Generator → ℤˣ}
    (hε : DifferBySigns o o' (D.spinGenerators s) ε) : D.IsCanonicalOrientation o' s := by
  classical
  refine ⟨h.1, h.2.1, AnalyticDiagram.holdsForGenericPath_mono h.2.2 fun J hJ x₀ hx₀ =>
    hasLaurentHomology_of_smul (σ := levelSigns D fun t => ε t.1)
      (linearCombination_smul fun t u => ?_) (fun f k hf b => ?_) (hJ x₀ hx₀)⟩
  · unfold AnalyticDiagram.twistedInfinityDifferential.count
    split_ifs with hu hl
    · rw [mul_zero]
    · refine (finsum_diskSign_eq hD (or := o) (ε := ε t.1 * ε u.1) (fun φ _ => ?_) J).trans ?_
      · obtain ⟨r, hr, -⟩ := SpinClass.existsUnique_mem_spinGenerators D t.1
        exact (differBySigns_iff hD).1 hε _
          (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hr hu φ ▸ hr) _ hu φ
      · rw [Units.val_mul]
        rfl
    · rw [mul_zero]
  · obtain ⟨-, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ := hf <;> rfl

/-- **Systems with the absolute signs** are canonical, when the diagram has a canonical system. -/
theorem isCanonicalOrientation_of_isAbsoluteFor (hD : 0 < D.genus)
    (h : D.IsCanonicalOrientation o s) (ho : IsAbsoluteFor s o') : D.IsCanonicalOrientation o' s :=
  let ⟨_, hε⟩ :=
    exists_differBySigns_of_isAbsoluteFor (isAbsoluteFor_of_isCanonicalOrientation hD h) ho
  isCanonicalOrientation_of_differBySigns hD h hε

end RefinedNotions.SignedNaturality

end
