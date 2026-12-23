/-
Signs of operators over a cylinder which act on forms and, complex linearly, on spinors.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Basic
import Canon.Lemmas.MonopoleFloer.Signs.PathSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedLimits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Signs which depend on the forms only

The operators over the cylinder may act on forms and on spinors separately, and complex linearly on
the spinors.  Then their signs are the products of signs on forms and of the complex signs on
spinors, up to one sign for each limit.  Gauge transformations keep the limits on forms, and so they
keep this sign.  So the signs of invertible operators only depend on the forms.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.eq_of_prodTerm`
-/

open scoped BoundedContinuousFunction Quaternion Topology
open Set Filter MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

open ContinuousLinearMap in
/-- Direct sums converge only if their summands do. -/
private theorem exists_tendsto_parts {ι X X₁ X₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {l : Filter ι} {e : X ≃L[ℝ] X₁ × X₂} {a : ι → X₁ →L[ℝ] X₁} {d : ι → X₂ →L[ℝ] X₂}
    {b : ι → X →L[ℝ] X} {β : X →L[ℝ] X} (hb : ∀ i x, e (b i x) = (a i (e x).1, d i (e x).2))
    (h : Tendsto b l (𝓝 β)) : ∃ α δ, Tendsto a l (𝓝 α) ∧ Tendsto d l (𝓝 δ) := by
  have h1 : Continuous fun T : X →L[ℝ] X => (fst ℝ X₁ X₂ ∘L e.toContinuousLinearMap) ∘L T ∘L
      e.symm.toContinuousLinearMap ∘L inl ℝ X₁ X₂ :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h2 : Continuous fun T : X →L[ℝ] X => (snd ℝ X₁ X₂ ∘L e.toContinuousLinearMap) ∘L T ∘L
      e.symm.toContinuousLinearMap ∘L inr ℝ X₁ X₂ :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact ⟨_, _, ((h1.tendsto β).comp h).congr fun i => ContinuousLinearMap.ext fun x => by simp [hb],
    ((h2.tendsto β).comp h).congr fun i => ContinuousLinearMap.ext fun x => by simp [hb]⟩

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {D : SliceDatum}

section Cylinder

variable (D) in
/-- Forms over the cylinder are cut into forms over two cylinders. -/
private def formCuts (a : ℝ) : Ioi (0 : ℝ) → Pieces D.metric.lineForms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 D.metric.cylinder.volume)
    (D.metric.lineForms.jets × D.metric.lineForms.jets)
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 D.metric.cylinder.volume ×
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 D.metric.cylinder.volume) :=
  (D.metric.cylinderEnd (-1) (by norm_num)).formCuts a

private theorem isGlueing_forms (a : ℝ) (r s t : D.metric.FormLimit) :
    IsGlueing atTop (D.formCuts a) (D.metric.formPaths (-1) r t) (D.metric.formPaths (-1) r s)
      (D.metric.formPaths (-1) s t) :=
  (D.metric.cylinderEnd (-1) (by norm_num)).isGlueing_formPaths a r s t

/-- Pairs over the cylinder are cut part by part. -/
private theorem isCarried_cuts (a : ℝ) (b : Ioi (0 : ℝ)) :
    (D.cuts (-1) (by norm_num) a b).IsCarried
      ((D.formCuts a b).beside (D.spinorCuts (-1) (by norm_num) a b))
      (prodJets D.metric.lineForms D.spinc.plus)
      (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume)
      ((prodJets D.metric.lineForms D.spinc.plus).prodCongr
        (prodJets D.metric.lineForms D.spinc.plus))
      ((lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume).prodCongr
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume)) := by
  have h := ((D.metric.cylinderEnd (-1) (by norm_num)).laterNeck a b.2).isCarried_pieces_prod
    (W := PiLp 2 fun _ : Fin 4 => ℝ) (W' := ℍ[ℝ]) (F := D.metric.lineForms) (F' := D.spinc.plus)
    (F₁ := D.metric.lineForms) (F₁' := D.spinc.plus) (F₂ := D.metric.lineForms)
    (F₂' := D.spinc.plus) (D.metric.lineForms.isIdentification_ofSet _)
    ((D.metric.isIdentification_lineForms _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
    (D.spinc.plus.isIdentification_ofSet _)
    ((D.spinors.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
  exact h

/-- The operator over the cylinder for terms which act on forms and on spinors. -/
private theorem line_eq_prodMap {a : ℝ →ᵇ D.FormPart} {d : ℝ →ᵇ D.SpinorPart}
    {b : ℝ →ᵇ D.ZeroTerm} (hb : ∀ r, b r = prodTerm D.metric.sliceForms D.spinors (a r, d r)) :
    (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume).toContinuousLinearMap ∘L
      D.line b ∘L (prodJets D.metric.lineForms D.spinc.plus).symm.toContinuousLinearMap =
        (D.metric.formLine a).prodMap (D.spinorLine d) := by
  have h := lineOperator_prod (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.metric.sliceForms) (F' := D.spinors) (G := D.metric.lineForms) (G' := D.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (fun _ => rfl) (fun _ => rfl) hb
  exact h

/-- Gauge transformations act on the operators over the cylinder. -/
private theorem mem_smul (g : D.turns) (s t : D.Limit)
    {T : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hT : T ∈ D.lines (-1) (by norm_num) s.term t.term) :
    (D.lpTurns g).toContinuousLinearMap ∘L T ∘L (D.jetTurns g).symm.toContinuousLinearMap ∈
      D.lines (-1) (by norm_num) (g • s).term (g • t).term := by
  have h := isLineAction (N := D) (-1) (by norm_num) (𝓛 := D.Limit) (τ := Limit.term)
    Limit.carriesTerm_smul
  exact h.mem g hT

end Cylinder

/-- The limit `s` acts on forms by `a` and on spinors by `d`. -/
private def HasSplitTerm (s : D.Limit) (a : D.metric.FormLimit) (d : D.SpinorTerm) : Prop :=
  s.term = prodTerm D.metric.sliceForms D.spinors (a.1, d.1)

variable (D) in
/-- A limit which acts on forms and, complex linearly, on spinors. -/
private structure PartLimit where
  limit : D.Limit
  form : D.metric.FormLimit
  spinor : D.SpinorTerm
  term_eq : HasSplitTerm limit form spinor

private theorem isClosed_isLinearTerm : IsClosed {d : D.SpinorPart |
    D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors d} := by
  simp only [IsComplexField.IsLinearTerm, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)

/-- Limits of terms which act on forms and, complex linearly, on spinors. -/
private theorem exists_partLimit {l : Filter ℝ} [l.NeBot] {s : D.Limit} {a : ℝ → D.FormPart}
    {d : ℝ → D.SpinorPart} {b : ℝ → D.ZeroTerm}
    (hb : ∀ r, b r = prodTerm D.metric.sliceForms D.spinors (a r, d r))
    (hd : ∀ r, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (d r))
    (h : Tendsto b l (𝓝 s.term)) : ∃ s' : D.PartLimit, s'.limit = s ∧
      Tendsto a l (𝓝 s'.form.1) ∧ Tendsto d l (𝓝 s'.spinor.1) := by
  obtain ⟨α, δ, hα, hδ⟩ := exists_tendsto_parts (e := prodSlice D.metric.sliceForms D.spinors)
    (fun r x => (congrArg (fun c => prodSlice D.metric.sliceForms D.spinors (c x)) (hb r)).trans
      (prodSlice_prodTerm x)) h
  have h1 : s.term = prodTerm D.metric.sliceForms D.spinors (α, δ) := tendsto_nhds_unique h
    ((((prodTerm D.metric.sliceForms D.spinors).continuous.tendsto _).comp
      (hα.prodMk_nhds hδ)).congr fun r => (hb r).symm)
  have h2 := isInvertible_summands (line_prodTerm h1 ▸
    ContinuousLinearMap.isInvertible_equiv_comp.2
      (ContinuousLinearMap.isInvertible_comp_equiv.2 s.isInvertible_line))
  exact ⟨⟨s, ⟨α, h2.1⟩, ⟨δ, isClosed_isLinearTerm.mem_of_tendsto hδ (.of_forall hd), h2.2⟩, h1⟩,
    rfl, hα, hδ⟩

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {σ : D.metric.FormLimit → D.metric.FormLimit → BorderFunction D.metric.lineForms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 D.metric.cylinder.volume)} {c : D.PartLimit → ℤ}

/-- The signs `ρ` are products at limits which act on forms and on spinors, up to the signs `c`. -/
private def IsPartSign (ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (σ : D.metric.FormLimit → D.metric.FormLimit → BorderFunction D.metric.lineForms.jets
      (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 D.metric.cylinder.volume)) (c : D.PartLimit → ℤ) : Prop :=
  ∀ (s t : D.PartLimit) {τ : BorderFunction D.spinc.pairs.jets
    (Lp PairSpace 2 D.metric.cylinder.volume)},
    IsMultiple (c s * c t) (D.lines (-1) (by norm_num) s.limit.term t.limit.term)
      (ρ s.limit t.limit) τ →
    IsSum (D.metric.formPaths (-1) s.form t.form) (σ s.form t.form)
      (D.spinorLines (-1) s.spinor t.spinor)
      (complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume))
      (carriedClass (prodJets D.metric.lineForms D.spinc.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume)
        (D.lines (-1) (by norm_num) s.limit.term t.limit.term))
      (τ.carried (prodJets D.metric.lineForms D.spinc.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume))

private theorem exists_isPartSign (hρ : D.IsLimitLine ρ)
    (hσ : ∀ s t, Orients (D.metric.formPaths (-1) s t) (σ s t))
    (m : ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop,
      Multiplies atTop (D.formCuts a) 1 (D.metric.formPaths (-1) r t) (σ r t)
        (D.metric.formPaths (-1) r s) (σ r s) (D.metric.formPaths (-1) s t) (σ s t)) :
    ∃ c : D.PartLimit → ℤ, (∀ s, c s * c s = 1) ∧ IsPartSign ρ σ c :=
  exists_isSum_lines (l := atTop) (Y := fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (Y₁ := fun a : Ioi (0 : ℝ) => D.formCuts a)
    (Y₂ := fun a : Ioi (0 : ℝ) => D.spinorCuts (-1) (by norm_num) a)
    (𝒟 := fun s t : D.PartLimit => D.lines (-1) (by norm_num) s.limit.term t.limit.term)
    (𝒟₁ := fun s t : D.PartLimit => D.metric.formPaths (-1) s.form t.form)
    (𝒟₂ := fun s t : D.PartLimit => D.spinorLines (-1) s.spinor t.spinor)
    (σ := fun s t : D.PartLimit => ρ s.limit t.limit)
    (σ₁ := fun s t : D.PartLimit => σ s.form t.form)
    (σ₂ := fun _ _ => complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume))
    (fun r s t => .of_forall fun a => isGlueing_limits a.1 r.limit s.limit t.limit)
    (fun r s t => .of_forall fun a => isGlueing_forms a.1 r.form s.form t.form)
    (fun r s t => .of_forall fun a => isGlueing_spinorLines _ a.1 r.spinor s.spinor t.spinor)
    (fun s t => hρ.orients s.limit t.limit) (fun s t => hσ s.form t.form)
    (fun s t => (isGlueing_spinorLines (by norm_num) 0 s.spinor s.spinor
      t.spinor).second.orients_complexSigns D.spinc.jetsI_comp_jetsI (spinorI_comp_spinorI _)
        fun _ hT => isAlmostComplex_of_mem_spinorLines (by norm_num) hT)
    (fun r s t => hρ.multiplies r.limit s.limit t.limit) (fun r s t => m r.form s.form t.form)
    (fun r s t => .of_forall fun a => multiplies_spinorLines _ a.1 r.spinor s.spinor t.spinor)
    (fun s t => hasParity_of_isAlmostComplex D.spinc.jetsI_comp_jetsI (spinorI_comp_spinorI _)
      fun _ hT => isAlmostComplex_of_mem_spinorLines (by norm_num) hT)
    (.of_forall fun a => .of_forall fun b => isCarried_cuts a.1 b)
    fun s t _ _ h₁ h₂ => prodMap_mem_lines_of_mem_pathOperators (by norm_num) h₁ h₂ s.term_eq
      t.term_eq

namespace IsPartSign

variable (h : IsPartSign ρ σ c) (hρ : D.IsLimitLine ρ)
include h

/-- **The signs of operators** whose terms act on forms and, complex linearly, on spinors. -/
private theorem eq_mul (hc : ∀ s, c s * c s = 1) {s t : D.PartLimit} {a : ℝ →ᵇ D.FormPart}
    {d : ℝ →ᵇ D.SpinorPart} {b : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ r, b r = prodTerm D.metric.sliceForms D.spinors (a r, d r))
    (hd : ∀ r, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (d r))
    (ha₁ : Tendsto a atTop (𝓝 s.form.1)) (ha₀ : Tendsto a atBot (𝓝 t.form.1))
    (hd₁ : Tendsto d atTop (𝓝 s.spinor.1)) (hd₀ : Tendsto d atBot (𝓝 t.spinor.1)) {k : ℕ}
    {ℓ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ} {ℓ' : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ' v = ℓ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hi : (withForms (D.line b) ℓ').IsInvertible) :
    ρ s.limit t.limit (withForms (D.line b) ℓ') =
      c s * c t * σ s.form t.form (withForms (D.metric.formLine a) ℓ) := by
  have k₁ : Tendsto (fun r : ℝ => -1 * r) atBot atTop := by
    simpa only [neg_one_mul] using tendsto_neg_atBot_atTop
  have k₂ : Tendsto (fun r : ℝ => -1 * r) atTop atBot := by
    simpa only [neg_one_mul] using tendsto_neg_atTop_atBot
  have m₁ : D.metric.formLine a ∈ D.metric.formPaths (-1) s.form t.form :=
    ⟨a, ha₁.comp k₁, ha₀.comp k₂, rfl⟩
  have m₂ : D.spinorLine d ∈ D.spinorLines (-1) s.spinor t.spinor :=
    ⟨d, hd₁.comp k₁, hd₀.comp k₂, rfl⟩
  exact eq_mul_of_isSum (by rw [mul_mul_mul_comm, hc, hc, one_mul]) (h s t) (line_eq_prodMap hb) hℓ
    m₁ m₂ hi (complexSigns_spinorLine hd)

include hρ

/-- The signs at complex linear limits. -/
private theorem mul_eq_one {a : D.metric.FormTerm} (hσ' : IsMultiple 1
      (D.metric.formPaths (-1) a.toLimit a.toLimit) (σ a.toLimit a.toLimit)
      (complexSigns D.metric.formJetsI D.metric.formLpI)) {β β' : D.ComplexTerm}
    {d d' : D.SpinorTerm} (hβ : HasSplitTerm (.inr β) a.toLimit d)
    (hβ' : HasSplitTerm (.inr β') a.toLimit d') :
    c ⟨.inr β, a.toLimit, d, hβ⟩ * c ⟨.inr β', a.toLimit, d', hβ'⟩ = 1 :=
  eq_one_of_isSum (J := D.jetsI) (J' := D.lpI)
    (h ⟨.inr β, a.toLimit, d, hβ⟩ ⟨.inr β', a.toLimit, d', hβ'⟩)
    (MetricFrame.formJetsI_comp_formJetsI D.isComplexField_sliceForms)
    MetricFrame.formLpI_comp_formLpI D.spinc.jetsI_comp_jetsI
    (spinorI_comp_spinorI D.metric.cylinder.volume) prodJets_jetsI lpProd_lpI
    (fun _ hT => MetricFrame.isAlmostComplex_of_mem_formLines (by norm_num) (s := a) (t := a) hT)
    (fun _ hT => isAlmostComplex_of_mem_spinorLines (by norm_num) hT)
    (isGlueing_limits 0 (.inr β) (.inr β) (.inr β')).second
    (isGlueing_forms 0 a.toLimit a.toLimit a.toLimit).second
    (isGlueing_spinorLines (by norm_num) 0 d d d').second (hρ.orients _ _)
    (hρ.eq_given ⟨β, rfl⟩ ⟨β', rfl⟩) hσ'

variable (hσ : ∀ s t, Orients (D.metric.formPaths (-1) s t) (σ s t)) (hc : ∀ s, c s * c s = 1)
include hσ hc

/-- Gauge transformations keep the signs of the operators. -/
private theorem mul_eq_of_smul (g : D.turns) {s t s' t' : D.PartLimit}
    (hs : s'.limit = g • s.limit) (ht : t'.limit = g • t.limit) (hs₁ : s'.form = s.form)
    (ht₁ : t'.form = t.form) : c s' * c t' = c s * c t := by
  obtain ⟨a₂, b₂, ha₂, hb₂, ha, hb⟩ := exists_turn_parts D.spinc (D.constantTurn g)
  obtain ⟨_, _, d, e⟩ := s'
  obtain ⟨_, _, d', e'⟩ := t'
  subst hs ht hs₁ ht₁
  have h1 := eq_of_isSum_of_isMultiple (a := D.jetTurns g) (b := D.lpTurns g)
    (by rw [mul_mul_mul_comm, hc, hc, one_mul]) (h s t)
    (h ⟨g • s.limit, s.form, d, e⟩ ⟨g • t.limit, t.form, d', e'⟩)
    (isGlueing_limits 0 (g • s.limit) (g • s.limit) (g • t.limit)).second
    (isGlueing_forms 0 s.form s.form t.form).second
    (isGlueing_spinorLines (by norm_num) 0 s.spinor s.spinor t.spinor).second
    (isGlueing_spinorLines (by norm_num) 0 d d d').second (hσ s.form t.form)
    D.spinc.jetsI_comp_jetsI (spinorI_comp_spinorI D.metric.cylinder.volume)
    (fun _ hT => isAlmostComplex_of_mem_spinorLines (by norm_num) hT)
    (fun _ hT => isAlmostComplex_of_mem_spinorLines (by norm_num) hT) ha hb ha₂ hb₂
    (fun _ hT => mem_smul g s.limit t.limit hT) (hρ.isKept g s.limit t.limit)
  exact h1

/-- **Gauge transformations keep the signs** of limits with the same part on forms. -/
private theorem eq_of_smul (hσ' : ∀ a : D.metric.FormTerm, IsMultiple 1
      (D.metric.formPaths (-1) a.toLimit a.toLimit) (σ a.toLimit a.toLimit)
      (complexSigns D.metric.formJetsI D.metric.formLpI)) (g : D.turns) {s s' : D.PartLimit}
    (hs : s'.limit = g • s.limit) (hs₁ : s'.form = s.form) : c s' = c s := by
  obtain ⟨a⟩ := MetricFrame.nonempty_formTerm D.isComplexField_sliceForms
  obtain ⟨d⟩ : Nonempty D.SpinorTerm := inferInstance
  obtain ⟨β, hβ⟩ : ∃ β : D.ComplexTerm,
      β.1 = prodTerm D.metric.sliceForms D.spinors (a.1, d.1) :=
    ⟨splitLimit a d, by dsimp only [splitLimit]⟩
  obtain ⟨d', hd⟩ := exists_smul_eq_prodTerm hβ g
  replace hβ : HasSplitTerm (.inr β) a.toLimit d := by delta HasSplitTerm; exact hβ
  replace hd : HasSplitTerm (.inr (g • β)) a.toLimit d' := by delta HasSplitTerm; exact hd
  have h1 := h.mul_eq_one hρ (hσ' a) hd hβ
  have h2 := h.mul_eq_of_smul hρ hσ hc g (s := s) (s' := s') (t := ⟨.inr β, a.toLimit, d, hβ⟩)
    (t' := ⟨.inr (g • β), a.toLimit, d', hd⟩) hs rfl hs₁ rfl
  linear_combination c ⟨.inr (g • β), a.toLimit, d', hd⟩ * h2 + c s * h1 -
    c s' * hc ⟨.inr (g • β), a.toLimit, d', hd⟩

end IsPartSign

/-- **Signs only depend on the forms** if the terms on spinors are complex linear. -/
theorem IsLimitLine.eq_of_prodTerm (hρ : D.IsLimitLine ρ) {x y : D.PlacedTerm} (g : D.turns)
    {a : ℝ →ᵇ D.FormPart} {c c' : ℝ →ᵇ D.SpinorPart} {b b' : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, b t = prodTerm D.metric.sliceForms D.spinors (a t, c t))
    (hb' : ∀ t, b' t = prodTerm D.metric.sliceForms D.spinors (a t, c' t))
    (hc : ∀ t, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (c t))
    (hc' : ∀ t, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (c' t))
    (h₀ : Tendsto b atBot (𝓝 x.1.2)) (h₁ : Tendsto b atTop (𝓝 y.1.2))
    (h₀' : Tendsto b' atBot (𝓝 x.1.2)) (h₁' : Tendsto b' atTop (𝓝 (g • y).1.2)) {k : ℕ}
    {ℓ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ} {ℓ' : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ' v = ℓ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hi : (withForms (D.line b) ℓ').IsInvertible) (hi' : (withForms (D.line b') ℓ').IsInvertible) :
    ρ (.inl (g • y)) (.inl x) (withForms (D.line b') ℓ') =
      ρ (.inl y) (.inl x) (withForms (D.line b) ℓ') := by
  obtain ⟨σ, hσ, m, hσ'⟩ := (D.metric.cylinderEnd (-1) (by norm_num)).exists_formSigns
    D.isComplexField_sliceForms
  obtain ⟨e, he, h⟩ := exists_isPartSign hρ hσ m
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_partLimit (s := .inl y) hb hc h₁
  obtain ⟨t, ht, ht₁, ht₂⟩ := exists_partLimit (s := .inl x) hb hc h₀
  obtain ⟨s', hs', hs₁', hs₂'⟩ := exists_partLimit (s := .inl (g • y)) hb' hc' h₁'
  obtain ⟨t', ht', ht₁', ht₂'⟩ := exists_partLimit (s := .inl x) hb' hc' h₀'
  have h3 := h.eq_mul he hb hc hs₁ ht₁ hs₂ ht₂ hℓ hi
  have h3' := h.eq_mul he hb' hc' hs₁' ht₁' hs₂' ht₂' hℓ hi'
  have h4 : s'.form = s.form := Subtype.ext (tendsto_nhds_unique hs₁' hs₁)
  have h5 : t'.form = t.form := Subtype.ext (tendsto_nhds_unique ht₁' ht₁)
  have h6 : e s' = e s := h.eq_of_smul hρ hσ he hσ' g (by rw [hs, hs']; rfl) h4
  have h7 : e t' = e t := h.eq_of_smul hρ hσ he hσ' 1 (by rw [ht, ht', one_smul]) h5
  rw [hs, ht] at h3
  rw [hs', ht', h4, h5, h6, h7] at h3'
  exact h3'.trans h3.symm

end FurtherProofs.MonopoleKnot.SliceDatum
