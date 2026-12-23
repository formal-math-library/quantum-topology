/-
The slice equation of a family with variable perturbations on forms of class `L²_2`.
-/
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.QuadraticFamily
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.SmoothSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Universal
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SmoothKernel
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SliceMap

/-!
# The slice equation on forms of class `L²_2`

In a family of metrics and smooth perturbations on an orbifold, with variable perturbations from a
smooth space, the slice equation near a solution is a smooth map of the parameters and of one-forms
of class `L²_2`, with values of class `L²_1`.

## Main result

* `Supplements.Orbifold.exists_contDiff_sliceEquation`: the map.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory Function
open FurtherProofs.InstantonKnot (ImaginaryForm Represents changeForm changeForm_one imaginary
  imaginaryBracket imaginaryPart imaginaryPart_toForm imaginarySymbol metricSymbol scalarPart
  scalarPart_apply symbolMap symbolMatrix toForm toForm_changeForm toForm_imaginaryBracket
  toForm_imaginaryPart valueForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.MetricBundle
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace Supplements.Orbifold

section Scalar

/-- The derivatives of the turns of the values keep the component which fixes the gauge. -/
private theorem valueForm_zero {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i)
    (i : Fin 4) : valueForm c 0 i = 0 ∧ valueForm c i 0 = 0 := by
  have h (i : Fin 4) : valueForm c 0 i = 0 := by
    fin_cases i <;> simp [valueForm, symbolMatrix, Fin.sum_univ_four]
  exact ⟨h i, by rw [FurtherProofs.InstantonKnot.valueForm_swap hc, h, neg_zero]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The component which fixes the gauge is a parallel part of the values, on a manifold. -/
private theorem isParallel_scalarPart_of_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : FurtherProofs.InstantonKnot.MetricFrame I M 4}
    (F : FurtherProofs.InstantonKnot.QuaternionBundle T) :
    FurtherProofs.InstantonKnot.IsParallel F.values F.values scalarPart.toLinearMap where
  turn {k x} _ p := by
    ext i : 1
    rw [ContinuousLinearMap.coe_coe, scalarPart_apply, scalarPart_apply, F.values_turn_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [F.values_turn_apply, FurtherProofs.PropertyP.valueTurn]
    · simp [F.values_turn_apply, FurtherProofs.PropertyP.valueTurn, Fin.sum_univ_succ]
  form {k x} _ i p := by
    have h := valueForm_zero fun a b => T.connection_swap k i a b x
    ext j : 1
    rw [ContinuousLinearMap.coe_coe, scalarPart_apply, scalarPart_apply, F.values_form_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [F.values_form_apply, (h _).1]
    · simp [F.values_form_apply, Fin.sum_univ_succ, (h _).2]

/-- The component which fixes the gauge, on values with imaginary coefficients. -/
private def scalarValue : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L scalarPart ∘L toForm.toContinuousLinearMap

private theorem toForm_scalarValue (a : ImaginaryForm 4) :
    toForm (scalarValue a) = scalarPart (toForm a) := by
  refine toForm_imaginaryPart fun i => ?_
  show (scalarPart (toForm a) i).re = 0
  rw [scalarPart_apply]
  refine Fin.cases ?_ (fun i => rfl) i
  exact FurtherProofs.InstantonKnot.re_toForm a 0

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

private theorem isParallel_scalarValue (F : QuaternionBundle T) :
    IsParallel F.imaginaryValues F.imaginaryValues scalarValue.toLinearMap :=
  IsParallel.comp (isParallel_projection (F.isInvariant_imaginary.tensor T.values))
    (IsParallel.comp (F := F.imaginaryValues) (F' := F.values) (F'' := F.values)
      (isParallel_scalarPart_of_manifold F.onCover) QuaternionBundle.isParallel_toForm_values)

end Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {A : M → FormSpace}

/-- The operators `g q` on one-forms are a smooth map of the parameter `q` and of the forms of class
`L²_2`, with values of class `L²_1`. -/
private def IsLifted (F : QuaternionBundle T) (g : Λ → (M → ImaginaryForm 4) → M → FormSpace) :
    Prop :=
  ∃ Ψ : Λ × F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
    ∀ q (w : F.imaginaryForms.testSections), Represents
      (F.imaginaryValues.jetValue (Ψ (q, F.imaginaryForms.testJet w))) (g q w.1)

namespace IsLifted

variable {g g' : Λ → (M → ImaginaryForm 4) → M → FormSpace}

private theorem add (h : IsLifted F g) (h' : IsLifted F g') :
    IsLifted F fun q w => g q w + g' q w := by
  obtain ⟨Ψ, hΨ, h1⟩ := h
  obtain ⟨Ψ', hΨ', h1'⟩ := h'
  refine ⟨fun y => Ψ y + Ψ' y, hΨ.add hΨ', fun q w => ?_⟩
  rw [map_add]
  exact (h1 q w).add (h1' q w)

private theorem smul (h : IsLifted F g) {c : Λ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsLifted F fun q w => c q • g q w := by
  obtain ⟨Ψ, hΨ, h1⟩ := h
  refine ⟨fun y => c y.1 • Ψ y, (hc.comp contDiff_fst).smul hΨ, fun q w => ?_⟩
  rw [map_smul]
  exact (h1 q w).smul (c q)

private theorem sum {ι : Type*} (s : Finset ι)
    {g : ι → Λ → (M → ImaginaryForm 4) → M → FormSpace} (h : ∀ i, IsLifted F (g i)) :
    IsLifted F fun q w => ∑ i ∈ s, g i q w := by
  choose Ψ hΨ h1 using h
  refine ⟨fun y => ∑ i ∈ s, Ψ i y, .sum fun i _ => hΨ i, fun q w => ?_⟩
  rw [map_sum]
  exact Represents.sum s fun i => h1 i q w

private theorem comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (h : IsLifted F g)
    {f : Q → Λ} (hf : ContDiff ℝ ∞ f) : IsLifted F fun q => g (f q) := by
  obtain ⟨Ψ, hΨ, h1⟩ := h
  exact ⟨fun y => Ψ (f y.1, y.2), hΨ.comp ((hf.comp contDiff_fst).prodMk contDiff_snd),
    fun q => h1 (f q)⟩

private theorem const {t : F.imaginaryValues.jets} {u : M → FormSpace}
    (h : Represents (F.imaginaryValues.jetValue t) u) :
    IsLifted F fun (_ : Λ) _ => u :=
  ⟨fun _ => t, contDiff_const, fun _ _ => h⟩

end IsLifted

section Metric

variable {G : Λ → T.Stretch} {K : Set M}

omit [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The changes of the components of one-forms with imaginary values. -/
private theorem isFieldFamily_changeForm (F : QuaternionBundle T)
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) : F.imaginaryForms.IsFieldFamily F.imaginaryForms K
      fun l x => changeForm ((G l).toFun x) - .id ℝ _ where
  isCompact := hK
  eq_zero l x hx := by rw [h l x hx, changeForm_one, sub_self]
  isSmoothFamily_cover {w} hw := by
    have h1 : F.imaginaryForms.cover.IsSmoothFamily univ
        fun l y => changeForm ((G l).toFun (OrbifoldSpace.proj y)) (w y) := by
      refine (FurtherProofs.InstantonKnot.QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily
        (FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.isSmoothFamily_components
          (F := F.onCover.toMetricBundle) hG
            (FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_toForm
              (F := F.onCover) hw).1.isSmoothFamily)).congr fun l _ y => ?_
      rw [← imaginaryPart_toForm (changeForm _ _)]
      exact congrArg imaginaryPart (PiLp.ext fun i => toForm_changeForm _ _ i)
    exact h1.sub hw.isSmoothFamily

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The equation for one of the metrics has imaginary values. -/
private theorem re_equation (G : T.Stretch) (hA : F.IsConnection A) (x : M) (i : Fin 4) :
    (F.theory.equation G A x i).re = 0 := by
  have h1 := (F.isConnection_components G).2 hA
  have h2 (j k : Fin 4) := QuaternionBundle.re_curvature h1.2 (h1.1.isDiffAt x) j k
  have h3 : F.theory.equation G A x i ∈ imaginary :=
    Fin.cases (zero_mem imaginary) (fun i => add_mem (S := Submodule ℝ ℍ[ℝ]) (h2 _ _) (h2 _ _)) i
  exact h3

/-- The equation for the metrics of a family with the gauge fixing of one of them, less the values
for the given metric. -/
private theorem isLifted_metric [FiniteDimensional ℝ Λ] (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) (hA : F.IsConnection A)
    {S : ℝ≥0} (hS : T.IsSobolevPiece univ S) : IsLifted F fun (l : Λ) w x =>
      F.theory.equation (G l) (A + fun y => toForm (w y)) x +
        F.theory.fixing (G l₀) A (fun y => toForm (w y)) x - F.theory.equation (G l₀) A x -
          (F.deformation A (fun y => toForm (w y)) x +
            (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x))) := by
  obtain ⟨β, Z, h1, h2, h3⟩ : ∃ (β : Λ → M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)
      (Z : Λ → M → (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4),
      F.imaginaryForms.IsFieldFamily F.imaginaryValues K β ∧
        F.imaginaryForms.forms.IsFieldFamily F.imaginaryValues K Z ∧
          ∀ l w x, F.imaginaryForms.IsSmooth w → (F.stretch (G l)).deformation ((G l).components A)
            ((G l).components fun y => toForm (w y)) x = F.deformation A (fun y => toForm (w y)) x +
              toForm (β l x (w x) + Z l x (F.imaginaryForms.gradient w x)) :=
    (QuaternionBundle.exists_isFieldFamily_deformation hG hK h (A := fun _ => A)
      hA.1.isSmoothFamily (fun _ => hA) hA fun _ _ _ => rfl).imp fun β hβ => ⟨_, hβ⟩
  have h5 : F.imaginaryValues.IsSmoothFamily univ fun l x =>
      imaginaryPart (F.theory.equation (G l) A x - F.theory.equation (G l₀) A x) := by
    have h4 := QuaternionBundle.isSmoothFamily_equation hG hA.1
    exact (isParallel_projection (F.isInvariant_imaginary.tensor T.values)).isSmoothFamily
      (h4.sub (h4.isSmooth (mem_univ l₀)).isSmoothFamily)
  have h6 (l : Λ) (x : M) (hx : x ∉ K) :
      imaginaryPart (F.theory.equation (G l) A x - F.theory.equation (G l₀) A x) = 0 := by
    rw [QuaternionBundle.equation_congr (hA.1.isSmoothAt x) ((h l x hx).trans (h l₀ x hx).symm),
      sub_self, map_zero]
  obtain ⟨m, hm, hmw⟩ := exists_contDiff_quadratic hS F.isParallelPairing_imaginaryBracket h5 h6 h1
    h2 (isFieldFamily_changeForm F hG hK h)
  let d (l : Λ) : F.imaginaryForms.secondJets →L[ℝ] F.imaginaryValues.jets :=
    h1.jetMap l ∘L F.imaginaryForms.toJet + h2.jetMap l ∘L F.imaginaryForms.gradientJet
  have hd : ContDiff ℝ ∞ d := (h1.contDiff_jetMap.clm_comp contDiff_const).add
    (h2.contDiff_jetMap.clm_comp contDiff_const)
  refine ⟨fun y => m y + mapJets (isParallel_scalarValue F) (d l₀ y.2 - d y.1 y.2),
    hm.add ((mapJets (isParallel_scalarValue F)).contDiff.comp
      (((d l₀).contDiff.comp contDiff_snd).sub ((hd.comp contDiff_fst).clm_apply contDiff_snd))),
    fun l w => ?_⟩
  have hJ := isSecondJet_testJet w
  have hd' (l : Λ) : F.imaginaryValues.jetValue (d l (F.imaginaryForms.testJet w)) =ᵐ[T.volume]
      fun x => β l x (w.1 x) + Z l x (F.imaginaryForms.gradient w.1 x) := by
    set J := F.imaginaryForms.testJet w
    have e1 : F.imaginaryValues.jetValue (h1.jetMap l (F.imaginaryForms.toJet J)) =ᵐ[T.volume]
        fun x => β l x (w.1 x) := (h1.isJet_jetMap (J := F.imaginaryForms.toJet J) hJ.fst l).fst_ae_eq
    have e2 : F.imaginaryValues.jetValue (h2.jetMap l (F.imaginaryForms.gradientJet J)) =ᵐ[T.volume]
        fun x => Z l x (F.imaginaryForms.gradient w.1 x) :=
      (h2.isJet_jetMap (J := F.imaginaryForms.gradientJet J) hJ.snd l).fst_ae_eq
    have e3 : F.imaginaryValues.jetValue (d l J) =
        F.imaginaryValues.jetValue (h1.jetMap l (F.imaginaryForms.toJet J)) +
          F.imaginaryValues.jetValue (h2.jetMap l (F.imaginaryForms.gradientJet J)) := map_add _ _ _
    rw [e3]
    exact (Lp.coeFn_add _ _).trans (e1.add e2)
  have ha := QuaternionBundle.isConnection_toForm (F := F) w.2.1
  set D : Λ → M → ImaginaryForm 4 := fun l x => β l x (w.1 x) +
    Z l x (F.imaginaryForms.gradient w.1 x) with hD
  have r1 : Represents (F.imaginaryValues.jetValue (mapJets (isParallel_scalarValue F)
      (d l₀ (F.imaginaryForms.testJet w) - d l (F.imaginaryForms.testJet w))))
      fun x => scalarPart (toForm (D l₀ x) - toForm (D l x)) := by
    filter_upwards [hd' l, hd' l₀, coeFn_jetValue_mapJets (isParallel_scalarValue F)
        (d l₀ (F.imaginaryForms.testJet w) - d l (F.imaginaryForms.testJet w)),
      Lp.coeFn_sub (F.imaginaryValues.jetValue (d l₀ (F.imaginaryForms.testJet w)))
        (F.imaginaryValues.jetValue (d l (F.imaginaryForms.testJet w)))] with x e2 e3 e4 e5
    have e6 : F.imaginaryValues.jetValue (d l₀ (F.imaginaryForms.testJet w) -
        d l (F.imaginaryForms.testJet w)) x = D l₀ x - D l x := by
      rw [map_sub]
      exact e5.trans (congrArg₂ (· - ·) e3 e2)
    rw [e4, e6]
    exact (toForm_scalarValue _).trans (congrArg scalarPart (map_sub toForm _ _))
  rw [map_add]
  refine (Represents.add (g := fun x => toForm _) ((hmw l (F.imaginaryForms.testJet w) w.1 hJ).mono
    fun x hx => congrArg toForm hx) r1).mono fun x hx => hx.trans ?_
  set a : M → FormSpace := fun y => toForm (w.1 y) with haw
  have e1 : (G l).components a x = toForm (changeForm ((G l).toFun x) (w.1 x)) :=
    PiLp.ext fun i => ((G l).components_apply a x i).trans (toForm_changeForm _ _ i).symm
  have e2 := QuaternionBundle.equation_add_fixing (F := F) (G l) (hA.1.isSmoothAt x)
    (ha.1.isSmoothAt x)
  have e3 := QuaternionBundle.fixing_eq (F := F) (G l) A a x
  have e4 := QuaternionBundle.fixing_eq (F := F) (G l₀) A a x
  have e5 (l : Λ) := h3 l w.1 x w.2.1
  have e6 : toForm (imaginaryPart (F.theory.equation (G l) A x - F.theory.equation (G l₀) A x)) =
      F.theory.equation (G l) A x - F.theory.equation (G l₀) A x := toForm_imaginaryPart fun i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, re_equation _ hA, re_equation _ hA, sub_zero]
  have e7 : w.1 x + (changeForm ((G l).toFun x) - .id ℝ _) (w.1 x) =
      changeForm ((G l).toFun x) (w.1 x) := add_sub_cancel _ _
  rw [e5, e1] at e2
  rw [e5] at e3 e4
  have e8 := eq_sub_of_add_eq e2
  rw [e3] at e8
  simp only [Pi.add_apply, e7, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  rw [e8, e4]
  simp only [map_add, map_smul]
  rw [e6]
  simp only [map_sub, map_add, toForm_imaginaryBracket, hD]
  module

end Metric

section Terms

/-- Smooth perturbations with compact support. -/
private theorem isLifted_toFun {Q : Perturbation F} (hQ : Q.IsSmoothTerm) {K : Set M}
    (hK : IsCompact K) (hQK : Q.support ⊆ K) (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    (∃ t : F.imaginaryValues.jets, Represents (F.imaginaryValues.jetValue t) (Q.toFun A)) ∧
      IsLifted F fun (_ : Λ) w => Q.toFun (A + fun y => toForm (w y)) := by
  obtain ⟨t, ht⟩ : ∃ t : F.imaginaryValues.jets,
      F.imaginaryValues.IsJet t.1 fun x => imaginaryPart (Q.toFun A x) :=
    ((isParallel_projection (F.isInvariant_imaginary.tensor T.values)).isSmooth
      (Q.isSmooth hA)).exists_isJet (HasCompactSupport.intro hK fun x hx => by
        rw [Q.eq_zero fun h => hx (hQK h), map_zero])
  have h1 : Represents (F.imaginaryValues.jetValue t) (Q.toFun A) :=
    ht.fst_ae_eq.mono fun x hx => (congrArg toForm hx).trans
      (toForm_imaginaryPart fun i => Q.re_eq_zero x i hA)
  obtain ⟨Ψ, hΨ, h2⟩ := hQ.exists_contDiff hA hk hC
  refine ⟨⟨t, h1⟩, fun y => t + Ψ y.2, contDiff_const.add (hΨ.comp contDiff_snd), fun _ w => ?_⟩
  rw [map_add, h2]
  exact (h1.add (Perturbation.toForm_jetMap hA hC (isSecondJet_testJet w).fst)).mono fun x hx =>
    hx.trans (add_sub_cancel _ _)

variable {X Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]
  {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {c : Λ → (M → FormSpace) → Φ}

/-- The value of a perturbation of a smooth space. -/
private theorem IsSmoothSpace.exists_represents (hD : IsSmoothSpace D) (hA : F.IsConnection A)
    {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) (w : X) : ∃ t : F.imaginaryValues.jets,
      Represents (F.imaginaryValues.jetValue t) ((D.perturbation w).toFun A) := by
  obtain ⟨G, -, h⟩ := hD.exists_contDiff hA hk
  have h0 := h w 0
  have h1 : (A + fun x => toForm ((0 : F.imaginaryForms.testSections).1 x)) = A :=
    (congrArg (A + ·) (funext fun _ => map_zero toForm)).trans (add_zero A)
  rw [h1] at h0
  exact ⟨_, h0⟩

/-- The perturbations of a family whose coefficients change. -/
private theorem isLifted_localTerm (hP : ∀ m, (P.localTerm m).IsSmoothTerm) (l₀ : Λ)
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) : IsLifted F fun (l : Λ) w =>
      ∑ m, (P.coefficient m (l₀ + l) • (P.localTerm m).toFun (A + fun y => toForm (w y)) +
        -P.coefficient m l₀ • (P.localTerm m).toFun A) := by
  refine IsLifted.sum Finset.univ fun m => ?_
  obtain ⟨⟨t, ht⟩, h⟩ := isLifted_toFun (Λ := Λ) (hP m) P.isCompact_core (P.support_subset m) hA hk
    hC
  have h1 : ContDiff ℝ ∞ fun l => P.coefficient m (l₀ + l) :=
    (P.contDiff_coefficient m).comp (contDiff_const.add contDiff_id)
  exact (h.smul h1).add ((IsLifted.const ht).smul contDiff_const)

/-- The variable perturbations. -/
private theorem IsSmoothSpace.isLifted (hD : IsSmoothSpace D) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (l₀ : Λ) (w₀ : ι → X) (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) : IsLifted F fun (q : Λ × (ι → X)) w =>
      ∑ i, (b i (l₀ + q.1) • (D.perturbation (w₀ i + q.2 i)).toFun (A + fun y => toForm (w y)) +
        -b i l₀ • (D.perturbation (w₀ i)).toFun A) := by
  refine IsLifted.sum Finset.univ fun i => ?_
  obtain ⟨t, ht⟩ := IsSmoothSpace.exists_represents hD hA hk (w₀ i)
  have h : IsLifted F fun (v : X) w => (D.perturbation v).toFun (A + fun y => toForm (w y)) :=
    hD.exists_contDiff hA hk
  have h1 : ContDiff ℝ ∞ fun q : Λ × (ι → X) => b i (l₀ + q.1) :=
    (hb i).comp (contDiff_const.add contDiff_fst)
  exact ((h.comp (f := fun q : Λ × (ι → X) => w₀ i + q.2 i) (by fun_prop)).smul h1).add
    ((IsLifted.const ht).smul contDiff_const)

/-- The equation for the given metric and the perturbation which does not change. -/
private theorem isLifted_fixedTerm {Q : Perturbation F} (hQ : Q.IsSmoothTerm)
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {S : ℝ≥0}
    (hS : T.IsSobolevPiece univ S) : IsLifted F fun (_ : Λ) w x =>
      F.deformation A (fun y => toForm (w y)) x +
        (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
          (Q.toFun (A + fun y => toForm (w y)) x - Q.toFun A x) := by
  have hC := F.imaginaryForms.isEmbedded hS
  have hb₀ : ∃ K, ∀ x, ‖A x‖ ≤ K := ⟨k, fun x => enorm_le_coe.1
    ((F.forms.enorm_le_orderSize 1 _ x).trans (hk x))⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := hQ.exists_contDiff_sliceMap hA hk hb₀ hC hS
  exact ⟨fun y => Ψ y.2, hΨ.comp contDiff_snd, fun _ w => by
    rw [hΨ']
    exact Perturbation.toForm_sliceMap hA hb₀ hC (isSecondJet_testJet w).fst⟩

omit [T2Space M] in
/-- The slice equation with variable perturbations as a sum. -/
private theorem sliceEquation_eq {l₀ : Λ} {w₀ : ι → X}
    (h0 : (P.universal D b c).equation ((l₀, w₀), A) = 0) (q : Λ × (ι → X)) (a : M → FormSpace)
    (x : M) : (P.universal D b c).sliceEquation ((l₀, w₀), A) (q, a) x =
      (F.theory.equation (P.metric (l₀ + q.1)) (A + a) x +
        F.theory.fixing (P.metric l₀) A a x - F.theory.equation (P.metric l₀) A x) +
          (P.fixedTerm.toFun (A + a) x - P.fixedTerm.toFun A x) +
            (∑ m, (P.coefficient m (l₀ + q.1) • (P.localTerm m).toFun (A + a) +
              -P.coefficient m l₀ • (P.localTerm m).toFun A)) x +
                (∑ i, (b i (l₀ + q.1) • (D.perturbation (w₀ i + q.2 i)).toFun (A + a) +
                  -b i l₀ • (D.perturbation (w₀ i)).toFun A)) x := by
  have h1 : F.theory.equation (P.metric l₀) A x + (P.fixedTerm.toFun A x +
      ∑ m, P.coefficient m l₀ • (P.localTerm m).toFun A x +
        (∑ i, b i l₀ • (D.perturbation (w₀ i)).toFun A) x) = 0 := congrFun h0 x
  have h2 : (P.universal D b c).sliceEquation ((l₀, w₀), A) (q, a) x =
      F.theory.equation (P.metric (l₀ + q.1)) (A + a) x + (P.fixedTerm.toFun (A + a) x +
        ∑ m, P.coefficient m (l₀ + q.1) • (P.localTerm m).toFun (A + a) x +
          (∑ i, b i (l₀ + q.1) • (D.perturbation (w₀ i + q.2 i)).toFun (A + a)) x) +
            F.theory.fixing (P.metric l₀) A a x := rfl
  rw [h2, ← sub_zero (_ + F.theory.fixing (P.metric l₀) A a x), ← h1]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_add_distrib,
    neg_smul, Finset.sum_neg_distrib]
  abel

/-- **The slice equation on forms of class `L²_2`** near a solution, for a family with smooth terms
and with variable perturbations from a smooth space. -/
theorem exists_contDiff_sliceEquation [FiniteDimensional ℝ Λ] (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hP : P.fixedTerm.IsSmoothTerm) (hP' : ∀ m, (P.localTerm m).IsSmoothTerm)
    (hD : IsSmoothSpace D) {l₀ : Λ} {w₀ : ι → X}
    (h0 : (P.universal D b c).equation ((l₀, w₀), A) = 0) (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {S : ℝ≥0} (hS : T.IsSobolevPiece univ S) :
    ∃ Ψ : (Λ × (ι → X)) × F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ q (w : F.imaginaryForms.testSections), Represents
        (F.imaginaryValues.jetValue (Ψ (q, F.imaginaryForms.testJet w)))
          ((P.universal D b c).sliceEquation ((l₀, w₀), A) (q, fun x => toForm (w.1 x))) := by
  have h1 := (isLifted_metric P.isSmoothFamily_metric P.isCompact_core
    (fun l x hx => P.metric_eq_one l hx) l₀ hA hS).comp (Q := Λ × (ι → X))
      (f := fun q => l₀ + q.1) (contDiff_const.add contDiff_fst)
  have h2 := isLifted_fixedTerm (Λ := Λ × (ι → X)) hP hA hk hS
  have h3 := (isLifted_localTerm hP' l₀ hA hk (F.imaginaryForms.isEmbedded hS)).comp
    (Q := Λ × (ι → X)) (f := Prod.fst) contDiff_fst
  have h4 := IsSmoothSpace.isLifted hD hb l₀ w₀ hA hk
  obtain ⟨Ψ, hΨ, h⟩ := ((h1.add h2).add h3).add h4
  refine ⟨Ψ, hΨ, fun q w => (h q w).mono fun x hx => hx.trans ?_⟩
  rw [sliceEquation_eq h0]
  simp only [Pi.add_apply]
  abel

end Terms

end Supplements.Orbifold
