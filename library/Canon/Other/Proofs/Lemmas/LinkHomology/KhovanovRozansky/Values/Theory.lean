import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.StepMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.UpToFactor

/-!
# The column theory of Khovanov–Rozansky homology

A rule that says which graded maps of homology belong to the cuts of columns gives, with the maps
of relabellings, a column theory valued in graded maps up to non-zero factors.

## Main definitions

* `LinkHomology.KhovanovRozansky.ColumnRule`, with its `ColumnRule.theory`;
* `LinkHomology.KhovanovRozansky.stepClass`: the classes of the maps of a step.

## Main results

* `LinkHomology.KhovanovRozansky.ColumnRule.isLawful_theory`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

/-- A choice, for each pair of cuts of a column and each degree, of graded maps of homology. -/
abbrev ColumnRule (n : ℕ) : Type :=
  ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : DrawnDiagram}, T.ColumnCut centre radius a b X.drawing Y.drawing → ℤ →
      GradedMap n X.diagram Y.diagram → Prop

variable {n : ℕ}

/-- The column theory of a rule: classes of its maps, and of the step maps of relabellings. -/
abbrev ColumnRule.theory (R : ColumnRule n) : ColumnTheory (UpToFactor n) where
  obj X := UpToFactor.of n X.diagram
  IsColumnMap K d f := ∃ φ, R K d φ ∧ f = φ.upToFactor
  IsRelabelMap M f := ∃ φ, IsStepMap n (.relabel M) φ ∧ f = φ.upToFactor

variable (n) in
/-- The classes of the maps of a step. -/
def stepClass (X Y : DrawnDiagram) (step : MovieStep X.diagram Y.diagram)
    (f : UpToFactor.of n X.diagram ⟶ UpToFactor.of n Y.diagram) : Prop :=
  ∃ χ, IsStepMap n step χ ∧ f = χ.upToFactor

/-- The map of a relabelling that changes no name is the identity up to a factor. -/
theorem IsStepMap.exists_eq_smul_id {D : LinkDiagram} {M : D.Relabelling D}
    (hc : M.crossing = Equiv.refl _) (hk : M.circle = Equiv.refl _) {φ : GradedMap n D D}
    (h : IsStepMap n (.relabel M) φ) : ∃ a : ℚ, a ≠ 0 ∧ φ = a • GradedMap.id n D := by
  have hd : φ.degree = 0 := by
    obtain ⟨_, _, _, _, hind⟩ := (isStepMap_relabel_iff n).1 h
    exact hind.1
  have hcomp : IsStepMap n (.relabel M) (GradedMap.comp φ φ) :=
    h.relabel_comp (fun c => by simp [hc]) (fun i => by simp [hk]) h
  obtain ⟨a, ha, e⟩ := h.exists_eq_smul_of_relabel hcomp
  refine ⟨a, ha, GradedMap.ext_of_degree hd fun i j j' hj => ?_⟩
  obtain rfl : j' = j := by rw [hj, hd, add_zero]
  have e' : φ i j' j' ∘ₗ φ i j' j' = a • φ i j' j' :=
    (GradedMap.comp_component φ φ (k := j') (by rw [hd, add_zero])).symm.trans
      (congrArg (fun ψ : GradedMap n D D => ψ i j' j') e)
  show φ i j' j' = a • GradedMap.id n D i j' j'
  rw [show GradedMap.id n D i j' j' = LinearMap.id from dif_pos rfl]
  exact LinearMap.ext fun x => (h.bijective_of_relabel i j').1
    ((LinearMap.congr_fun e' x).trans (by simp))

/-- The theory of a rule is lawful when the rule does not see motions beyond the cuts and serves
cuts over missed discs. -/
theorem ColumnRule.isLawful_theory (R : ColumnRule n)
    (hmotion : ∀ {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {S : LinkCobordism K₀ K₁}
      {centre : ℝ × ℝ} {radius a b : ℝ} {X Y : DrawnDiagram}
      {K : T.ColumnCut centre radius a b X.drawing Y.drawing} {d : ℤ} {φ : _}
      (N : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
      (hplane : ∀ x, N.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
      (hspace : ∀ i j, N.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
      (hcircle : ∀ j, N.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j),
        R K d φ → R (K.withMotion N hplane hspace hcircle) d φ)
    (hmissed : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
      {X Y : DrawnDiagram}, T.IsColumn centre radius a b → T.IsSliceAt a X.link →
        T.IsSliceAt b Y.link →
        (∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius) →
        (∀ τ ∈ Icc a b, T.IsGenericOver τ univ) →
        ∀ K : T.ColumnCut centre radius a b X.drawing Y.drawing, ∃ φ, R K 0 φ) :
    R.theory.IsLawful where
  exists_relabel M := let ⟨φ, hφ, _⟩ := exists_isStepMap_relabel n M; ⟨_, φ, hφ, rfl⟩
  relabel_unique := by
    rintro X Y M f g ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact GradedMap.upToFactor_eq_iff.2 (hφ.exists_eq_smul_of_relabel hψ)
  relabel_refl := by
    rintro X M f hc hk ⟨φ, hφ, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hφ.exists_eq_smul_id hc hk
    exact (GradedMap.upToFactor_eq_iff.2 ⟨a, ha, rfl⟩).symm.trans (GradedMap.upToFactor_id _)
  relabel_comp := by
    rintro X Y Z M N P f g - - hc hk ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨_, hφ.relabel_comp hc hk hψ, (GradedMap.upToFactor_comp φ ψ).symm⟩
  withMotion := by
    rintro L₀ L₁ K₀ K₁ T S centre radius a b X Y K d f N hplane hspace hcircle ⟨φ, hφ, rfl⟩
    exact ⟨φ, hmotion N hplane hspace hcircle hφ, rfl⟩
  exists_missed hcol ha hb hout hgen K :=
    let ⟨φ, hφ⟩ := hmissed hcol ha hb hout hgen K; ⟨_, φ, hφ, rfl⟩

end Canon.LinkHomology.KhovanovRozansky
