/-
Operators over the cylinder in which forms do not depend on spinors.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumLines

/-!
# Triangular operators over the cylinder

If the functions and one-forms do not depend on the spinors, an operator with conditions on the
one-forms is invertible as soon as its parts on forms and on spinors are.  So it stays invertible
while the dependence of the spinors on the forms is removed.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_of_hasParts`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- **Triangular operators with conditions** on the first part stay invertible while the second
part changes its dependence on the first one. -/
private theorem isInvertible_of_triangular {E F E₁ F₁ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {k : ℕ}
    {L L' : E →L[ℝ] F} {p : E → E₁} {q : F →L[ℝ] F₁} {A : E₁ → F₁} {ℓ : E₁ → Fin k → ℝ}
    {ℓ' : E →L[ℝ] Fin k → ℝ} (hℓ : ∀ v, ℓ' v = ℓ (p v)) (hL : ∀ v, q (L v) = A (p v))
    (hL' : ∀ v, q (L' v) = A (p v)) (h : ∀ v, p v = 0 → L v = L' v)
    (hA : ∀ v, A v = 0 → ℓ v = 0 → v = 0) (hi : (withForms L ℓ').IsInvertible) :
    (withForms L' ℓ').IsInvertible := by
  obtain ⟨K, hK⟩ := hi
  have h0 {v : E} (h1 : L v = 0) (h2 : ℓ' v = 0) : v = 0 := by
    have h3 : K (v, 0) = 0 := (congrArg (fun T => T (v, 0)) hK).trans (Prod.ext h1 h2)
    exact congrArg Prod.fst (K.map_eq_zero_iff.1 h3)
  have h1 (f : F) (r : Fin k → ℝ) : ∃ v, L v = f ∧ ℓ' v = r := by
    obtain ⟨⟨v, w⟩, hv⟩ := K.surjective (f, r)
    have h3 := (congrArg (fun T => T (v, w)) hK).symm.trans hv
    exact ⟨v, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have h2 {v : E} (hv : A (p v) = 0) (hv' : ℓ' v = 0) : L v = L' v :=
    h v (hA _ hv ((hℓ v).symm.trans hv'))
  have h3 : (L'.prod ℓ').IsInvertible := by
    refine ⟨.ofBijective _ (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
      (LinearMap.range_eq_top.2 fun ⟨f, r⟩ => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    · have h3 : L' v = 0 := congrArg Prod.fst hv
      have h4 : ℓ' v = 0 := congrArg Prod.snd hv
      exact h0 ((h2 (by rw [← hL', h3, map_zero]) h4).trans h3) h4
    · obtain ⟨v, rfl, rfl⟩ := h1 f r
      obtain ⟨w, hw, hw'⟩ := h1 (L' v - L v) 0
      have h3 := h2 (by rw [← hL, hw, map_sub, hL, hL', sub_self]) hw'
      refine ⟨v - w, Prod.ext ?_ ?_⟩
      · show L' (v - w) = L v
        rw [map_sub, ← h3, hw, sub_sub_cancel]
      · show ℓ' (v - w) = ℓ' v
        rw [map_sub, hw', sub_zero]
  exact h3.comp ⟨ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ), rfl⟩

/-- The first part of a direct sum. -/
private theorem fst_apply_of_prodMap {E F E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {L : E →L[ℝ] F}
    {p : E ≃L[ℝ] E₁ × E₂} {q : F ≃L[ℝ] F₁ × F₂} {A : E₁ →L[ℝ] F₁} {C : E₂ →L[ℝ] F₂}
    (h : q.toContinuousLinearMap ∘L L ∘L p.symm.toContinuousLinearMap = A.prodMap C) (v : E) :
    (q (L v)).1 = A (p v).1 := by
  simpa using congrArg Prod.fst (DFunLike.congr_fun h (p v))

/-- The dependence of the second part on the first one is removed along a line. -/
private theorem segment_apply {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {p : E ≃L[ℝ] E₁ × E₂} {β β' : E →L[ℝ] E} {α : E₁ →L[ℝ] E₁} {κ : E₂ →L[ℝ] E₂}
    (h₁ : ∀ v, (p (β v)).1 = α (p v).1) (h₂ : ∀ w, (p (β (p.symm (0, w)))).2 = κ w)
    (h : ∀ v, p (β' v) = α.prodMap κ (p v)) (z : ℝ) :
    (∀ v, (p (((1 - z) • β + z • β') v)).1 = α (p v).1) ∧
      ∀ v, (p v).1 = 0 → β v = ((1 - z) • β + z • β') v := by
  have h3 (x y : E) : p ((1 - z) • x + z • y) = (1 - z) • p x + z • p y := by
    rw [map_add, map_smul, map_smul]
  refine ⟨fun v => (congrArg Prod.fst (h3 (β v) (β' v))).trans ?_, fun v hv => p.injective ?_⟩
  · rw [h, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h₁]
    exact (add_smul _ _ _).symm.trans (by rw [sub_add_cancel, one_smul])
  · have h4 : p (β v) = p (β' v) := by
      refine Prod.ext ((h₁ v).trans (congrArg Prod.fst (h v)).symm) ?_
      have h5 : v = p.symm (0, (p v).2) :=
        (p.symm_apply_apply v).symm.trans (congrArg _ (Prod.ext hv rfl))
      rw [h]
      exact (congrArg (fun w => (p (β w)).2) h5).trans (h₂ _)
    refine Eq.trans ?_ (h3 (β v) (β' v)).symm
    rw [← h4, ← add_smul, sub_add_cancel, one_smul]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : MetricBundle T V} {F' : MetricBundle T V'}
  {c c' : ℝ →ᵇ Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}
  {f : Lp (WithLp 2 (V × V')) 2 T.cylinder.volume}

/-- Terms with the same first part. -/
private theorem fst_sliceTerm_congr
    (h : ∀ t v, (prodSlice F F' (c t v)).1 = (prodSlice F F' (c' t v)).1) :
    (lpProd V V' T.cylinder.volume ((F.prod F').sliceTerm c f)).1 =
      (lpProd V V' T.cylinder.volume ((F.prod F').sliceTerm c' f)).1 := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [(isParallel_fstL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL
      ((F.prod F').sliceTerm c f), (isParallel_fstL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL
      ((F.prod F').sliceTerm c' f), coeFn_sliceEquiv_sliceTerm c f,
    coeFn_sliceEquiv_sliceTerm c' f] with t h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [h3, h4]
  exact h t _

/-- Terms which agree on the second part. -/
private theorem sliceTerm_congr (h : ∀ t v, (prodSlice F F' v).1 = 0 → c t v = c' t v)
    (hf : (lpProd V V' T.cylinder.volume f).1 = 0) :
    (F.prod F').sliceTerm c f = (F.prod F').sliceTerm c' f := by
  refine (F.prod F').sliceEquiv.injective (Lp.ext ?_)
  have h0 : F.sliceEquiv (lpProd V V' T.cylinder.volume f).1 =ᵐ[volume] 0 := by
    rw [hf, map_zero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [(isParallel_fstL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL f, h0,
    coeFn_sliceEquiv_sliceTerm c f, coeFn_sliceEquiv_sliceTerm c' f] with t h1 h2 h3 h4
  rw [h3, h4]
  exact h t _ (h1.symm.trans h2)

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {X X' W W' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [FiniteDimensional ℝ X'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame V'}
  {G : MetricBundle Ψ.frame.cylinder X} {G' : MetricBundle Ψ.frame.cylinder X'}
  {γ : Fin (n + 1) → X →L[ℝ] W} {γ' : Fin (n + 1) → X' →L[ℝ] W'} {L : X →L[ℝ] V} {L' : X' →L[ℝ] V'}
  {K : V →L[ℝ] W} {K' : V' →L[ℝ] W'} {L₀ : WithLp 2 (X × X') →L[ℝ] WithLp 2 (V × V')}
  {K₀ : WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W')}
  {a : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b b' : ℝ →ᵇ Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

private theorem lineOperator_apply (G : MetricBundle Ψ.frame.cylinder X) (v : G.jets) :
    F.lineOperator G γ L K a v = G.diracOperator γ 0 v +
      K.compLpL 2 _ (F.sliceTerm a (L.compLpL 2 _ (G.jetValue v))) :=
  diracOperator_eq_add v

/-- The first part of an operator over a cylinder on a sum. -/
private theorem fst_lineOperator (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd))
    (v : (G.prod G').jets) :
    (lpProd W W' Ψ.frame.cylinder.volume
      ((F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ b v)).1 =
    (lpProd W W' Ψ.frame.cylinder.volume ((G.prod G').diracOperator (prodSymbol γ γ') 0 v)).1 +
      K.compLpL 2 Ψ.frame.cylinder.volume (lpProd V V' Ψ.frame.cylinder.volume
        ((F.prod F').sliceTerm b (L₀.compLpL 2 Ψ.frame.cylinder.volume
          ((G.prod G').jetValue v)))).1 := by
  have h1 := congrArg Prod.fst (lpProd_compLpL (μ := Ψ.frame.cylinder.volume) h'
    ((F.prod F').sliceTerm b (L₀.compLpL 2 Ψ.frame.cylinder.volume ((G.prod G').jetValue v))))
  have h2 := map_add (lpProd W W' Ψ.frame.cylinder.volume)
    ((G.prod G').diracOperator (prodSymbol γ γ') 0 v)
    (K₀.compLpL 2 Ψ.frame.cylinder.volume ((F.prod F').sliceTerm b
      (L₀.compLpL 2 Ψ.frame.cylinder.volume ((G.prod G').jetValue v))))
  exact (congrArg (fun f => (lpProd W W' Ψ.frame.cylinder.volume f).1)
    (lineOperator_apply (G.prod G') v)).trans ((congrArg Prod.fst h2).trans (congrArg (_ + ·) h1))

/-- The operators over a cylinder on a sum agree on the second part. -/
private theorem lineOperator_congr (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (hb : ∀ t v, (prodSlice F F' v).1 = 0 → b t v = b' t v) {v : (G.prod G').jets}
    (hv : (prodJets G G' v).1 = 0) :
    (F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ b v =
      (F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ b' v := by
  have h1 := congrArg Prod.fst (lpProd_compLpL (μ := Ψ.frame.cylinder.volume) h
    ((G.prod G').jetValue v))
  have h2 : (lpProd X X' Ψ.frame.cylinder.volume ((G.prod G').jetValue v)).1 = 0 :=
    (congrArg G.jetValue hv).trans (map_zero _)
  have h3 := sliceTerm_congr hb (h1.trans ((congrArg (L.compLpL 2 Ψ.frame.cylinder.volume)
    h2).trans (map_zero _)))
  exact (lineOperator_apply (G.prod G') v).trans ((congrArg (fun f => _ + K₀.compLpL 2 _ f)
    h3).trans (lineOperator_apply (G.prod G') v).symm)

/-- The first part of a triangular operator over a cylinder. -/
private theorem fst_lineOperator_eq (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd))
    (hb : ∀ t v, (prodSlice F F' (b t v)).1 = a t (prodSlice F F' v).1) (v : (G.prod G').jets) :
    (fstL 2 ℝ W W').compLpL 2 Ψ.frame.cylinder.volume
      ((F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ b v) =
        F.lineOperator G γ L K a (prodJets G G' v).1 := by
  obtain ⟨b', hb'⟩ := exists_prodTerm (F' := F') a 0
  have h1 := fst_apply_of_prodMap (lineOperator_prod (G := G) (G' := G') (γ := γ) (γ' := γ') h h'
    hb') v
  have h2 (t v) : (prodSlice F F' (b t v)).1 = (prodSlice F F' (b' t v)).1 :=
    (hb t v).trans (congrArg Prod.fst ((congrArg (fun β => prodSlice F F' (β v)) (hb' t)).trans
      ((prodSlice F F').apply_symm_apply _))).symm
  exact (fst_lineOperator h' v).trans ((congrArg (fun f => _ + K.compLpL 2 _ f)
    (fst_sliceTerm_congr h2)).trans ((fst_lineOperator h' v).symm.trans h1))

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {D : SliceDatum} {a : ℝ →ᵇ D.FormPart} {c : ℝ →ᵇ D.SpinorPart} {b b' : ℝ →ᵇ D.ZeroTerm}

/-- Terms which act on forms and on spinors. -/
private theorem prodSlice_apply (hb' : ∀ t, b' t = prodTerm _ _ (a t, c t)) (t : ℝ)
    (v : Completion (SmoothSection D.pairs)) : prodSlice D.metric.sliceForms D.spinors (b' t v) =
      (a t).prodMap (c t) (prodSlice D.metric.sliceForms D.spinors v) :=
  (congrArg (fun β : D.ZeroTerm => prodSlice D.metric.sliceForms D.spinors (β v)) (hb' t)).trans
    ((prodSlice D.metric.sliceForms D.spinors).apply_symm_apply _)

/-- The part on forms. -/
private theorem fst_line (hb : ∀ (t : ℝ) (v : Completion (SmoothSection D.pairs)),
    (prodSlice D.metric.sliceForms D.spinors (b t v)).1 =
      a t (prodSlice D.metric.sliceForms D.spinors v).1) (v : D.spinc.pairs.jets) :
    (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).compLpL 2 D.metric.cylinder.volume (D.line b v) =
      D.metric.formLine a (prodJets D.metric.lineForms D.spinc.plus v).1 := by
  have h := fst_lineOperator_eq (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.metric.sliceForms) (F' := D.spinors) (G := D.metric.lineForms) (G' := D.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (fun _ => rfl) (fun _ => rfl) hb v
  exact h

/-- The part on spinors. -/
private theorem line_congr (hb : ∀ (t : ℝ) (v : Completion (SmoothSection D.pairs)),
    (prodSlice D.metric.sliceForms D.spinors v).1 = 0 → b t v = b' t v) {v : D.spinc.pairs.jets}
    (hv : (prodJets D.metric.lineForms D.spinc.plus v).1 = 0) : D.line b v = D.line b' v := by
  have h := lineOperator_congr (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.metric.sliceForms) (F' := D.spinors) (G := D.metric.lineForms) (G' := D.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (L₀ := slicePair.toContinuousLinearEquiv)
    (K₀ := slicePair.symm.toContinuousLinearEquiv) (fun _ => rfl) hb hv
  exact h

/-- **Operators with conditions on forms stay invertible** while the dependence of the spinors on
the forms is removed. -/
theorem isInvertible_of_hasParts {a : ℝ →ᵇ D.FormPart} {c : ℝ →ᵇ D.SpinorPart}
    {b b' : ℝ →ᵇ D.ZeroTerm} (hb : ∀ t, HasParts (b t) (a t) (c t))
    (hb' : ∀ t, b' t = prodTerm _ _ (a t, c t)) {k : ℕ}
    {ℓ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ} {ℓ' : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ' v = ℓ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hi : (withForms (D.line b) ℓ').IsInvertible)
    (ha : ∀ v, D.metric.formLine a v = 0 → ℓ v = 0 → v = 0) (z : ℝ) :
    (withForms (D.line ((1 - z) • b + z • b')) ℓ').IsInvertible := by
  have h (t) := segment_apply (p := prodSlice D.metric.sliceForms D.spinors) (hb t).form_eq
    (hb t).spinor_eq (prodSlice_apply hb' t) z
  exact isInvertible_of_triangular hℓ (fst_line fun t => (hb t).form_eq)
    (fst_line (b := (1 - z) • b + z • b') fun t => (h t).1)
    (fun v hv => line_congr (b := b) (b' := (1 - z) • b + z • b') (fun t => (h t).2) hv) ha hi

end FurtherProofs.MonopoleKnot.SliceDatum
