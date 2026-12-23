/-
The continuation maps of constant equations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Enlargement
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Constant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.ConstantOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.LineSigns

/-!
# The continuation maps of constant equations

On a cylinder between two regular data which differ only in the allowed pairs we consider the
equations of the slices, constant in time.  Their isolated solutions are the monopoles of the slice.
The signs of these solutions agree, since the linearised equations do not depend on the time.  So
the continuation map is the inclusion of the chains, up to one sign.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.Enlargement.line_normalSigns`: the signs of the data do
  not depend on the allowed pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_map_eq`: **the continuation
  map of constant equations**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.map_eq`: its sign.
-/

open scoped ContDiff
open Set MeasureTheory
open FurtherProofs.AdmissibleFloer (mapOfMatrix mapOfMatrix_single_apply)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace CountedDatum.Enlargement

variable {N : CountedDatum} (X : N.Enlargement)

/-- The signs of the operators do not depend on the allowed pairs. -/
theorem line_normalSigns (s t : N.Label) :
    X.datum.normalSigns.line (s.allow X.subset) (t.allow X.subset) = N.normalSigns.line s t := by
  rw [CountedDatum.line_normalSigns, CountedDatum.line_normalSigns]
  exact SliceDatum.IsRegular.officialSigns_allow N.isRegular X.isRegular X.subset N.orientation s t

end CountedDatum.Enlargement

section Congr

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {l : Filter ι}
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ χ' : ℤ} {𝒟 : Set (E →L[ℝ] F)}
  {σ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁}
  {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {σ₂ σ₂' : BorderFunction E₂ F₂}

private theorem multiplies_congr (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (eχ : χ = χ')
    (e₂ : 𝒟₂ = 𝒟₂') (f₂ : σ₂ = σ₂') : Multiplies l P χ' 𝒟 σ 𝒟₁ σ₁ 𝒟₂' σ₂' := by
  subst eχ e₂ f₂
  exact h

variable {a : E ≃L[ℝ] E₁} {b : F ≃L[ℝ] F₁} {p q : ℕ} {R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

private theorem corner_carried_eq {K : E₁ →L[ℝ] F₁}
    (hR : corner R = b.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap) :
    corner (carried a b R) = K := by
  rw [corner_carried, hR]
  ext u
  simp

variable (a b R) in
private theorem carried_symm_carried : carried a.symm b.symm (carried a b R) = R :=
  ContinuousLinearMap.ext fun x => by
    have h : (a.symm (a x.1), x.2) = x := Prod.ext (a.symm_apply_apply x.1) rfl
    exact Prod.ext ((b.symm_apply_apply _).trans (congrArg (fun y => (R y).1) h))
      (congrArg (fun y => (R y).2) h)

end Congr

namespace SpincBundle.Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N : CountedDatum} {X : N.Enlargement}
  {W : S.Continuation N X.datum}
  {j : OpenPartialHomeomorph (ℝ × N.Slice) M} (hj : N.spinc.pairs.IsIdentification S.pairs j)
  (hs : j.source = univ) (ht : j.target = univ) {c : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.toEnds.map (.inl ()) p = j (p.1 + -1 * c, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.toEnds.map (.inr ()) p = j (p.1 + 1 * c, p.2))
  {ρ : ∀ k, (slices N X.datum k).metric.FormTerm} {o : FormSigns T}
  (σ : W.NormalSigns (fun _ => 0) parity (endSigns N X.datum) ρ o)

include hl hr in
private theorem exists_isMultiple_line : ∃ e : ℤ, e * e = 1 ∧ ∀ x,
    IsMultiple e (X.datum.between (Cobordism.allowLimits X.subset x))
      (X.datum.normalSigns.line (X.datum.late (Cobordism.allowLimits X.subset x))
        (X.datum.early (Cobordism.allowLimits X.subset x)))
        (Cobordism.carriedSigns hj hs ht (σ.sign x 1)) := by
  have h' : (-1 : ℝ) * -1 = 1 := by norm_num
  refine Cobordism.exists_isMultiple_between (D := N.toSliceDatum) (A := X.allowed)
    (hA := X.gaugeField_mem) X.subset hj hs ht hl hr (X.datum.normalSigns.isNormalLine h')
    X.isRegular (p := X.datum.parity) (X.datum.hasParity_lines X.isRegular.hasRegularLines
      X.datum.orientation (fun _ => rfl) (-1) h')
    (fun x => (σ.areCoherent.orientsMoving x).isOperatorClass 1)
    (fun x => (σ.areCoherent.orientsMoving x).orients 1) (fun x t => ?_) fun x t => ?_
  · refine multiplies_congr (σ.areCoherent.multiplies x (.inl ()) t 1) ?_
      (congrArg₂ (N.lines (-1) h') (SliceDatum.Label.term_allow X.subset _).symm
        (SliceDatum.Label.term_allow X.subset t).symm)
      ((endSigns_neg_one _ _).trans (X.line_normalSigns _ t).symm)
    have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [endSign, h1]
  · refine multiplies_congr (σ.areCoherent.multiplies x (.inr ()) t 1) ?_ rfl (endSigns_one _ _)
    simp only [endSign, Sum.elim_inr, if_true, lt_irrefl, and_false, finsum_false, finsum_zero,
      mul_zero, ZMod.val_zero, pow_zero, mul_one]
    have h1 := Cobordism.parity_eq X.subset hj hs ht hl hr
      (SliceDatum.isGlueing_lines X.isRegular.hasRegularLines 1 (one_mul 1) 0
        (X.datum.early (Cobordism.allowLimits X.subset x))
        (X.datum.early (Cobordism.allowLimits X.subset x))
        (X.datum.late (Cobordism.allowLimits X.subset x))).whole (σ.hasParity x 1)
      (X.datum.hasParity_lines X.isRegular.hasRegularLines X.datum.orientation (fun _ => rfl) 1
        (one_mul 1) _ _)
    rw [h1, mul_comm]
    rfl

/-- The complex structure of pairs over manifolds which are identified. -/
private theorem jetEquiv_pairI {A : S.pairs.jets →L[ℝ] S.pairs.jets} (hA : S.IsPairI 1 A)
    (u : S.pairs.jets) : hj.jetEquiv hs ht (A u) = N.jetsI (hj.jetEquiv hs ht u) := by
  refine N.spinc.pairs.injective_jetValue (Lp.ext ?_)
  have h1 := hj.toIsIdentification.ae_comp (hA u)
  have h2 := hj.toIsIdentification.coeFn_lpEquiv hs ht (S.pairs.jetValue (A u))
  have h3 := hj.toIsIdentification.coeFn_lpEquiv hs ht (S.pairs.jetValue u)
  rw [← hj.jetValue_jetEquiv hs ht] at h2 h3
  filter_upwards [SliceDatum.coeFn_jetValue_jetsI (hj.jetEquiv hs ht u), h1, h2, h3]
    with x h4 h5 h6 h7
  have h8 (p : PairSpace) : matrixMap ((1 : T.Metric).toFun (j x)) p = p :=
    congrArg (· p) matrixMap_one
  have h9 := h5 (hs ▸ mem_univ x)
  rw [h8, h8] at h9
  exact h6.trans (h9.trans ((congrArg pairI h7.symm).trans h4.symm))

include hl hr in
/-- At complex linear limits the signs are those of the complex structure. -/
private theorem eq_of_isMultiple {η : ℤˣ}
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x))
    (hη : ∀ (x : ∀ k, (slices N X.datum k).ComplexTerm) (G : T.Metric) A, S.IsPairI G A →
      IsMultiple η (W.operators (fun k => .inr (x k)) G)
        (complexSigns A (pairI.compLpL 2 T.volume)) (σ.sign (fun k => .inr (x k)) G)) {e : ℤ}
    (hm : ∀ x, IsMultiple e (X.datum.between (Cobordism.allowLimits X.subset x))
      (X.datum.normalSigns.line (X.datum.late (Cobordism.allowLimits X.subset x))
        (X.datum.early (Cobordism.allowLimits X.subset x)))
        (Cobordism.carriedSigns hj hs ht (σ.sign x 1))) : e = η := by
  obtain ⟨A, hA⟩ := W.exists_isPairI hI 1
  let t (k) : (slices N X.datum k).ComplexTerm := Classical.arbitrary _
  let x (k) : (slices N X.datum k).Label := .inr (t k)
  let a := (hj.jetEquiv hs ht).toContinuousLinearEquiv
  let b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv
  have h0 : IsOperatorClass (X.datum.between (Cobordism.allowLimits X.subset x)) :=
    (SliceDatum.isGlueing_lines X.isRegular.hasRegularLines 1 (one_mul 1) 0
      (X.datum.early (Cobordism.allowLimits X.subset x))
      (X.datum.early (Cobordism.allowLimits X.subset x))
      (X.datum.late (Cobordism.allowLimits X.subset x))).whole
  obtain ⟨p, q, K, hK, i⟩ := h0.exists_isInvertible
  have h1 := hm x K hK i
  have h2 : corner (carried a.symm b.symm K) ∈ W.operators x 1 :=
    corner_carried_symm_mem (Cobordism.carriedOperator_mem X.subset hj hs ht hl hr hK)
  have h3 := hη t 1 A hA _ h2 (isInvertible_carried i)
  have h4 := X.datum.normalSigns.isMultiple_complexSigns (one_mul 1) (t (.inl ())) (t (.inr ())) K
    hK i
  have hb (v) : b (pairI.compLpL 2 T.volume v) = N.lpI (b v) := by
    refine Lp.ext ?_
    filter_upwards [hj.toIsIdentification.coeFn_lpEquiv hs ht (pairI.compLpL 2 T.volume v),
      hj.toIsIdentification.coeFn_lpEquiv hs ht v, SliceDatum.coeFn_lpI (b v),
      hj.toIsIdentification.ae_comp (pairI.coeFn_compLpL v)] with y h6 h7 h8 h9
    exact h6.trans ((h9 (hs ▸ mem_univ y)).trans ((congrArg pairI h7.symm).trans h8.symm))
  have hJ : pairI.compLpL 2 T.volume ∘L pairI.compLpL 2 T.volume = -.id ℝ _ :=
    compLpL_comp_self (ContinuousLinearMap.ext pairI_pairI)
  have h5 := isMultiple_complexSigns (a := a) (b := b) (K := N.jetsI) (K' := N.lpI) hA.comp_self hJ
    (jetEquiv_pairI hj hs ht hA) hb (fun K hK => W.isAlmostComplex_of_mem_operators hI hA hK) _ h2
    (isInvertible_carried i)
  have h6 := congrArg (fun R => complexSigns N.jetsI N.lpI R) (carried_symm_carried a.symm b.symm K)
  rw [one_mul] at h4 h5
  rw [endSigns_one] at h4
  have h7 := ((σ.areCoherent.orientsMoving x).orients 1).mul_self h2 (isInvertible_carried i)
  have h8 := h3.symm.trans (h1.trans (congrArg (e * ·) (h4.symm.trans (h6.symm.trans h5))))
  rw [h3] at h7
  linear_combination (η - e) * h7 - η ^ 2 * complexSigns A (pairI.compLpL 2 T.volume)
    (carried a.symm b.symm K) * h8

/-- A monopole as the limit at both ends. -/
private def bothEnds (X : N.Enlargement) (B : N.Monopole) : ∀ k, (slices N X.datum k).Monopole
  | .inl _ => B
  | .inr _ => ⟨B.1, B.2.toIsMonopole, X.subset B.2.mem_allowed⟩

private theorem sign_eq {e : ℤ} (hm : ∀ x,
      IsMultiple e (X.datum.between (Cobordism.allowLimits X.subset x))
        (X.datum.normalSigns.line (X.datum.late (Cobordism.allowLimits X.subset x))
          (X.datum.early (Cobordism.allowLimits X.subset x)))
        (Cobordism.carriedSigns hj hs ht (σ.sign x 1)))
    {B : N.Monopole} {p q : ℕ} (hp : p = 0) (hq : q = 0)
    {R : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)}
    (hR : corner R = carriedOperator hj hs ht (SliceDatum.Label.operator (.inl B)))
    (hi : R.IsInvertible) : σ.sign (fun k => .inl (bothEnds X B k)) 1 R = e := by
  let a := (hj.jetEquiv hs ht).toContinuousLinearEquiv
  let b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv
  let t : X.datum.Label := .inl (bothEnds X B (.inr ()))
  have h1 : corner (carried a b R) = SliceDatum.Label.operator (N := N.toSliceDatum) (.inl B) :=
    corner_carried_eq hR
  have h3 := hm (fun k => .inl (bothEnds X B k)) (carried a b R)
    (mem_of_eq_of_mem h1 (t.operator_mem_lines (one_mul 1))) (isInvertible_carried hi)
  have h4 : X.datum.normalSigns.line t t (carried a b R) = 1 :=
    SliceDatum.sign_operator_eq_one (D := X.datum.toSliceDatum)
      (X.datum.normalSigns.isNormalLine (by norm_num)) t hp hq h1 (isInvertible_carried hi)
  exact (congrArg (fun R => σ.sign (fun k => .inl (bothEnds X B k)) 1 R)
    (carried_symm_carried a b R)).symm.trans
    (h3.trans ((congrArg (e * ·) h4).trans (mul_one e)))

private theorem sgn_eq {e : ℤ} (hm : ∀ x,
      IsMultiple e (X.datum.between (Cobordism.allowLimits X.subset x))
        (X.datum.normalSigns.line (X.datum.late (Cobordism.allowLimits X.subset x))
          (X.datum.early (Cobordism.allowLimits X.subset x)))
        (Cobordism.carriedSigns hj hs ht (σ.sign x 1)))
    {P : S.Family Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1) {B : N.Monopole}
    {u : M → PairSpace} (hu : ((), u) ∈ P.solutions (W.near (bothEnds X B)))
    (hK : (P.problem fun _ _ => ()).fieldOperator ((), u) =
      carriedOperator hj hs ht (SliceDatum.Label.operator (.inl B)))
    (hr' : (P.problem fun _ _ => ()).IsRegular ((), u)) :
    ((σ.areClassSigns isRegular_slices (orientations N X.datum) parity_eq).signs isRegular_slices hP
      fun k => (bothEnds X B k).toClass).sgn ((), u)
        ((P.problem fun _ _ => ()).linearization ((), u)) = e := by
  have h1 := (σ.areClassSigns isRegular_slices (orientations N X.datum) parity_eq).isGivenBy
    isRegular_slices hP univ (bothEnds X B)
  obtain ⟨L, hL, hi⟩ := hr'
  have h2 : ((), u) ∈ P.solutions (withLimits W.toEnd fun k => (bothEnds X B k).toClass) :=
    ⟨hu.1, W.near_subset _ hu.2⟩
  have h3 : corner (bordered L) = carriedOperator hj hs ht (SliceDatum.Label.operator (.inl B)) :=
    (corner_bordered L).trans ((Family.fst_comp_eq_fieldOperator hL hu.1.isField).trans hK)
  have h4 := h1.sign_eq (y := ⟨((), u), hu.1, mem_univ _, hu.2⟩) (S := bordered L)
    (h3.trans hK.symm) (isInvertible_bordered hi)
  have h5 : hP.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hP1
  rw [hL.linearization_eq]
  refine (dif_pos h2).trans (h4.trans ?_)
  exact (congrArg (fun G => σ.sign (fun k => .inl (bothEnds X B k)) G (bordered L)) h5).trans
    (sign_eq hj hs ht σ hm Module.finrank_zero_of_subsingleton Module.finrank_zero_of_subsingleton
      h3 (isInvertible_bordered hi))

/-- The four-manifold between the larger data. -/
private abbrev enlargeBoth (W : S.Continuation N N) (X : N.Enlargement) :
    S.Continuation X.datum X.datum :=
  W.change ⟨N.perturbation, N.isTame, X.allowed, X.gaugeField_mem⟩
    ⟨N.perturbation, N.isTame, X.allowed, X.gaugeField_mem⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem isCylinder_enlargeBoth {W : S.Continuation N N}
    {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M} (h : W.IsCylinder j) :
    (enlargeBoth W X).IsCylinder j :=
  ⟨h.source_eq, h.isIdentification_plus, h.isIdentification_minus, h.disjoint, h.iUnion_target,
    h.exists_shift⟩

omit [SigmaCompactSpace M] in
private theorem tendsTo {W : S.Continuation N N} {P : S.Family Unit}
    (hP : P.IsCylindrical (W.enlarge X)) {z : Unit × (M → PairSpace)}
    {s : ∀ k, (slices N X.datum k).CriticalClass}
    (hz : z ∈ P.solutions (withLimits (W.enlarge X).toEnd s)) :
    (enlargeBoth W X).TendsTo (fun _ => X.toClass (s (.inl ()))) (fun _ => s (.inr ())) z.2 := by
  obtain ⟨w, hw, hzw, y, hy, hwy⟩ :=
    Ends.exists_isAsymptotic_of_mem_withLimits (W.enlarge X) isRegular_slices hP.hasEnds hz.1 hz.2
  refine ⟨w, hw, hzw, fun _ => y (.inl ()), fun _ => y (.inr ()), fun _ => hy (.inl ()),
    fun _ => hy (.inr ()), hwy.1, Sum.rec (fun _ => ?_) fun _ => hwy.2 (.inr ())⟩
  obtain ⟨r, δ, hδ, h⟩ := hwy.2 (.inl ())
  exact ⟨r, δ, hδ, h.time_eq_zero, h.pathNorm_le⟩

private theorem mapOfMatrix_eq_smul {α β : Type*} [Finite β] {f : α → β → ℤ} {g : α → β} {χ : ℤˣ}
    (h : ∀ a b, g a ≠ b → f a b = 0) (h' : ∀ a, f a (g a) = χ) :
    mapOfMatrix f = χ • Finsupp.lmapDomain ℤ ℤ g := by
  refine Finsupp.lhom_ext fun a n => Finsupp.ext fun b => (mapOfMatrix_single_apply ..).trans ?_
  by_cases hab : g a = b
  · subst hab
    simp [h', Units.smul_def, mul_comm]
  · simp [h a b hab, Finsupp.single_eq_of_ne' hab]

/-- The continuation map of constant equations, for signs in normal form. -/
private theorem exists_eq_smul {W : S.Continuation N N}
    {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M} (h : W.IsCylinder j)
    (σ : (W.enlarge X).NormalSigns (fun _ => 0) parity (endSigns N X.datum) ρ o)
    (hσ : (W.enlarge X).signs = (σ.areClassSigns isRegular_slices (orientations N X.datum)
      parity_eq).signSystem isRegular_slices) :
    ∃ χ : ℤˣ, (∀ {P : S.Family Unit} (hP : P.IsCylindrical (W.enlarge X)), h.IsConstant P →
      (W.enlarge X).map hP = χ • X.map) ∧ ∀ {η : ℤˣ},
        (∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) →
        (∀ (x : ∀ k, (slices N X.datum k).ComplexTerm) (G : T.Metric) A, S.IsPairI G A →
          IsMultiple η ((W.enlarge X).operators (fun k => .inr (x k)) G)
            (complexSigns A (pairI.compLpL 2 T.volume)) (σ.sign (fun k => .inr (x k)) G)) →
        χ = η := by
  have ht : (j ()).target = univ := eq_univ_of_forall fun x =>
    (mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))).elim fun _ hx => hx
  obtain ⟨r, hr⟩ := h.exists_shift
  have hl (p : ℝ × N.Slice) (hp : 0 < -1 * p.1) : (W.enlarge X).toEnds.map (.inl ()) p =
      j () (p.1 + -1 * r, p.2) :=
    ((hr () p).1 (by linarith)).trans (congrArg (fun t => j () (t, p.2)) (by ring))
  have hl' (p : ℝ × N.Slice) (hp : 0 < 1 * p.1) : (W.enlarge X).toEnds.map (.inr ()) p =
      j () (p.1 + 1 * r, p.2) :=
    ((hr () p).2 (by linarith)).trans (congrArg (fun t => j () (t, p.2)) (by ring))
  obtain ⟨e, he, hm⟩ := exists_isMultiple_line
    (isIdentification_pairs (h.isIdentification_plus ())) (h.source_eq ()) ht hl hl' σ
  refine ⟨⟨e, e, he, he⟩, fun {P} hP hPc => ?_, fun hI hη => Units.ext (eq_of_isMultiple
    (isIdentification_pairs (h.isIdentification_plus ())) (h.source_eq ()) ht hl hl' σ hI hη hm)⟩
  have h₂ := isCylinder_enlargeBoth (X := X) h
  have hP₂ : P.IsAdapted (enlargeBoth W X).toEnd := hP.hasEnds.isAdapted.imp fun R hR =>
    Sum.rec (fun _ => hR (.inl ())) fun _ => hR (.inr ())
  have hPc₂ : h₂.IsConstant P := ⟨hPc.metric_eq, hPc.term_eq⟩
  have ho (s) := ((W.enlarge X).signs.isCoherent hP).isInvariant s
  have h1 (a : N.CriticalClass) (b : X.datum.CriticalClass) (hab : X.toClass a ≠ b) :
      (W.enlarge X).entries hP univ a b = 0 :=
    h₂.number_eq_zero (fun _ => X.isRegular) hP₂ hPc₂ (ho (limits a b))
      (fun _ hz => tendsTo hP hz) fun h => hab (congrFun h ())
  have h2 (B : N.Monopole) :
      (W.enlarge X).entries hP univ B.toClass (X.toClass B.toClass) = e := by
    obtain ⟨u, hu⟩ := h.exists_comp_eq fun _ => N.pathEquiv (0, fun _ => B.1)
    have h3 := h₂.isAsymptotic_of_comp_eq (fun _ => B.2.smooth) hu
    have h4 : IsAsymptotic (W.enlarge X).toEnd u fun k => (bothEnds X B k).1 := by
      refine ⟨h3.1, Sum.rec (fun _ => ?_) fun _ => h3.2 (.inr ())⟩
      obtain ⟨r, δ, hδ, h⟩ := h3.2 (.inl ())
      exact ⟨r, δ, hδ, h.time_eq_zero, h.pathNorm_le⟩
    have h5 : limits B.toClass (X.toClass B.toClass) = fun k => (bothEnds X B k).toClass :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    have h6 := h4.mem_near
    have h7 := h₂.mem_solutions (fun _ => X.isRegular) hP₂ hPc₂ (a := fun _ => X.toClass B.toClass)
      (fun _ => (bothEnds X B (.inr ())).isRepresentedBy) hu
    have h8 := h₂.number_eq_sgn (fun _ => X.isRegular) hP₂ hPc₂
      (ho fun k => (bothEnds X B k).toClass) (fun _ hz => tendsTo hP hz)
      (fun _ => (bothEnds X B (.inr ())).isRepresentedBy) hu ((W.enlarge X).near_subset _ h6)
    have h9 := h₂.isRegular_const (fun _ => X.isRegular) hP₂ hPc₂
      (a := fun _ => X.toClass B.toClass) (fun _ => (bothEnds X B (.inr ())).isRepresentedBy) hu
    obtain ⟨L, hL, -⟩ := id h9
    have h10 := hPc.fieldOperator_eq (i := ()) ht (hu ()) N.isRegular h7.1.isField hL
    have h11 := sgn_eq (isIdentification_pairs (h.isIdentification_plus ())) (h.source_eq ()) ht σ
      hm hP hPc.metric_eq ⟨h7.1, h6⟩ h10 h9
    refine (congrArg ((W.enlarge X).signs.number hP univ) h5).trans (h8.trans ?_)
    rw [hσ]
    exact h11
  have := X.isRegular.finite_criticalClass
  refine mapOfMatrix_eq_smul h1 fun a => ?_
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  exact (SliceDatum.Monopole.isRepresentedBy ⟨x, hx.isGenerator⟩).eq hx ▸ h2 ⟨x, hx.isGenerator⟩

/-- **The continuation map of constant equations** is the inclusion of the chains, up to sign. -/
theorem _root_.FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_map_eq
    {W : S.Continuation N N} {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M}
    (h : W.IsCylinder j) (X : N.Enlargement) :
    ∃ χ : ℤˣ, ∀ {P : S.Family Unit} (hP : P.IsCylindrical (W.enlarge X)), h.IsConstant P →
      (W.enlarge X).map hP = χ • X.map := by
  obtain ⟨ρ, o, σ, hσ⟩ := (W.enlarge X).exists_signs_eq
  exact (exists_eq_smul h σ hσ).imp fun _ hχ => hχ.1

/-- **The sign of the continuation map of constant equations** is the one at complex linear
limits. -/
theorem _root_.FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.map_eq
    {W : S.Continuation N N} {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M}
    (h : W.IsCylinder j)
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) {η : ℤˣ}
    (hη : (W.enlarge X).IsComplexSign η) {P : S.Family Unit} (hP : P.IsCylindrical (W.enlarge X))
    (hPc : h.IsConstant P) : (W.enlarge X).map hP = η • X.map := by
  obtain ⟨ρ, o, σ, hσ, hη⟩ := hη
  obtain ⟨χ, hχ, hχη⟩ := exists_eq_smul h σ hσ
  exact hχη hI hη ▸ hχ hP hPc

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
