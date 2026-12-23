/-
Regular data of a piece in another basis of its first homology.
-/
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeCurried
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree

/-!
# Regular data in another basis

The products of powers of the coordinate maps of a datum are coordinate maps of any other basis
of first homology modulo torsion.  With the real class read in that basis the form of the class,
the pairings with the degrees and the chamber are unchanged, so this is a datum with the same
monopoles and, against a centre, the same classes.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Data.changeBasis`: the datum in the other basis.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.periods_changeBasis`: its class is the same.
* `SeibergWitten.TorsionSide.TorusManifold.Data.relClass_changeBasis`: so are the classes of
  its monopoles.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

section Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image under a linear map of a bilinear expression in two smooth maps is smooth. -/
private theorem contDiffOn_bilinear_comp {P Q R W : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
    [NormedSpace ℝ R] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : R →L[ℝ] W)
    (β : P →L[ℝ] Q →L[ℝ] R) {a : E → P} {b : E → Q} {s : Set E} {n : WithTop ℕ∞}
    (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s) :
    ContDiffOn ℝ n (fun z => L (β (a z) (b z))) s :=
  L.contDiff.comp_contDiffOn ((β.contDiff.comp_contDiffOn ha).clm_apply hb)

set_option maxSynthPendingDepth 3 in
/-- The wedge product of a smooth one-form with a smooth form is smooth. -/
private theorem isSmoothForm_wedgeOne {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {k : ℕ}
    (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) :
    IsSmoothForm I (wedgeOne I B α β) := fun x₀ =>
  (contDiffOn_bilinear_comp (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V₃)
    (wedgeOneCurried (E := E) (k := k) B) (hα x₀) (hβ x₀)).congr fun z _ => by
    rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
    rfl

end Wedge

/-- Products of integral powers of maps to the circle are smooth, have the combinations of their
classes and the combinations of their angular forms. -/
theorem prod_zpow_circleMap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] {ι : Type*}
    (F : ι → X → ℂ)
    (α : ι → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ)
    (hF : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F i)) (hw : ∀ i, IsWindingHom (F i) (α i))
    (a : ι → ℤ) (s : Finset ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => ∏ i ∈ s, F i x ^ a i) ∧
      IsWindingHom (fun x => ∏ i ∈ s, F i x ^ a i) (∑ i ∈ s, a i • α i) ∧
      ∀ x, angularForm (𝓡 3) (fun y => ∏ i ∈ s, F i y ^ a i) x =
        ∑ i ∈ s, (a i : ℝ) • angularForm (𝓡 3) (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contMDiff_const, ?_,
      fun x => by simp [CircleLattice.angularForm_const]⟩
    simpa [CircleLattice.turn] using
      FrameHodge.isWindingHom_turn (continuous_const (X := X) (y := (0 : ℝ)))
  | insert i s hi ih =>
    have hne : ∀ x, F i x ≠ 0 := fun x h => by simpa [h] using (hw i).2.1 x
    have hwk : ∀ k : ℤ, IsWindingHom (fun x => F i x ^ k) (k • α i) := fun k => by
      induction k with
      | zero =>
        simpa [CircleLattice.turn] using
          FrameHodge.isWindingHom_turn (continuous_const (X := X) (y := (0 : ℝ)))
      | succ k ihk =>
        simpa [zpow_add₀ (hne _), add_zsmul] using isWindingHom_mul ihk (hw i)
      | pred k ihk =>
        rw [show (fun x => F i x ^ (-(k : ℤ) - 1)) = fun x => F i x ^ (-(k : ℤ)) / F i x from
          funext fun x => by rw [zpow_sub₀ (hne x), zpow_one], sub_zsmul, one_zsmul]
        exact isWindingHom_div ihk (hw i)
    have hsm := fun x => CircleLattice.angularForm_zpow (hF i) (hw i).2.1 x (a i)
    refine ⟨?_, ?_, fun x => ?_⟩
    · simp only [Finset.prod_insert hi]
      exact fun x => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
        ((hsm x).1.prodMk_space ih.1)) x
    · simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      exact isWindingHom_mul (hwk _) ih.2.1
    · simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      rw [angularForm_mul (𝓡 3) ((hsm x).1.mdifferentiableAt (by simp))
        (ih.1.mdifferentiableAt (by simp)) (by simp [(hw i).2.1]) (ih.2.1.2.1 x), (hsm x).2,
        ih.2.2]

namespace TorusManifold

variable {P : TorusManifold} {n n' : ℕ} {b : Basis (Fin n) ℤ P.H}
  {b' : Basis (Fin n') ℤ P.H}

/-- The changes of coordinates of two bases are inverse. -/
theorem sum_coord_mul_coord (b : Basis (Fin n) ℤ P.H) (b' : Basis (Fin n') ℤ P.H)
    (j k : Fin n) :
    ∑ l, b.coord j (b' l) * b'.coord l (b k) = if k = j then 1 else 0 := by
  have h := congrArg (b.coord j) (b'.sum_repr (b k))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self] at h
  simp only [Basis.coord_apply, mul_comm (b.repr (b' _) j)]
  rw [h, Finsupp.single_apply]

/-- A real class pairs with coordinates in each basis alike. -/
theorem sum_sum_coord_mul (b : Basis (Fin n) ℤ P.H) (b' : Basis (Fin n') ℤ P.H)
    (p X : Fin n → ℝ) :
    ∑ l, (∑ j, p j * (b.coord j (b' l) : ℝ)) * (∑ k, (b'.coord l (b k) : ℝ) * X k) =
      ∑ j, p j * X j := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have : ∀ k, ∑ l, p j * (b.coord j (b' l) : ℝ) * ((b'.coord l (b k) : ℝ) * X k) =
      p j * ((if k = j then 1 else 0 : ℤ) : ℝ) * X k := fun k => by
    rw [← sum_coord_mul_coord b b' j k, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => this k]
  simp

namespace Data

variable (d : P.Data b) (b' : Basis (Fin n') ℤ P.H)

/-- The coordinate maps of the other basis. -/
def circleMapIn (l : Fin n') (x : P.carrier) : ℂ :=
  ∏ j, d.circleMap j x ^ b'.coord l (b j)

private theorem circleMapIn_spec (l : Fin n') :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (d.circleMapIn b' l) ∧
      IsWindingHom (d.circleMapIn b' l) ((b'.coord l).toAddMonoidHom.comp P.classMap) ∧
      ∀ x, angularForm (𝓡 3) (d.circleMapIn b' l) x =
        ∑ j, (b'.coord l (b j) : ℝ) • angularForm (𝓡 3) (d.circleMap j) x := by
  obtain ⟨h₁, h₂, h₃⟩ := prod_zpow_circleMap d.circleMap _ d.contMDiff_circleMap
    d.isWindingHom_circleMap (fun j => b'.coord l (b j)) Finset.univ
  refine ⟨h₁, ?_, h₃⟩
  suffices key : (b'.coord l).toAddMonoidHom.comp P.classMap =
      ∑ j, b'.coord l (b j) • (b.coord j).toAddMonoidHom.comp P.classMap by
    rw [key]; exact h₂
  refine AddMonoidHom.ext fun (c : SingularHomology.integralH1 P.carrier) => ?_
  show b'.coord l (P.classMap c) = _
  conv_lhs => rw [← b.sum_repr (P.classMap c), map_sum]
  simp [mul_comm]

/-- The components of the forms of the other coordinate maps. -/
theorem angularForm_circleMapIn_apply (l : Fin n') (x : P.carrier)
    (v : Fin 1 → TangentSpace (𝓡 3) x) :
    angularForm (𝓡 3) (d.circleMapIn b' l) x v =
      ∑ j, (b'.coord l (b j) : ℝ) * angularForm (𝓡 3) (d.circleMap j) x v := by
  rw [(d.circleMapIn_spec b' l).2.2 x, ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

/-- The degree of a field in the other coordinates. -/
theorem degree_circleMapIn {u : P.Field} (hu : IsEndField d.isFrame d.endField u) (l : Fin n') :
    IsTuraevClass.degree P.orientation d.isFrame (d.circleMapIn b' l) u =
      ∑ j, (b'.coord l (b j) : ℝ) * d.degree u j := by
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  rw [degree_eq_integral_of_horizontal P.orientation d.isFrame d.orientation_eq d.isFrame
    (d.circleMapIn_spec b' l).1 hu.contMDiff hu.ne_zero hK hK2]
  simp only [degree, d.degree_eq_integral hu]
  rw [Finset.sum_congr rfl fun j _ => mul_left_comm _ (4 * π)⁻¹ _, ← Finset.mul_sum]
  congr 1
  simp only [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ =>
    (d.integrable_degree_integrand hu j).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [PreData.angularComponent, d.angularForm_circleMapIn_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-- The pairing of the class with the degrees is unchanged. -/
theorem sum_mul_degree_circleMapIn {u : P.Field} (hu : IsEndField d.isFrame d.endField u) :
    ∑ l, (∑ j, d.periods j * (b.coord j (b' l) : ℝ)) *
        IsTuraevClass.degree P.orientation d.isFrame (d.circleMapIn b' l) u =
      ∑ j, d.periods j * IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u := by
  rw [Finset.sum_congr rfl fun l _ => congrArg _ (d.degree_circleMapIn b' hu l)]
  exact sum_sum_coord_mul b b' d.periods fun j => d.degree u j

/-- The pairing of the class with a perturbation is unchanged on a closed piece. -/
theorem sum_mul_integral_circleMapIn [CompactSpace P.carrier] (u : P.Field) :
    ∑ l, (∑ j, d.periods j * (b.coord j (b' l) : ℝ)) * Manifold.integral (𝓡 3) P.orientation
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) (d.circleMapIn b' l)) (d.form u)) =
      ∑ j, d.periods j * Manifold.integral (𝓡 3) P.orientation
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (d.circleMap j))
          (d.form u)) := by
  refine Eq.trans (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
    (sum_sum_coord_mul b b' d.periods _)
  have hs : ∀ j, IsSmoothForm (𝓡 3) (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) (d.circleMap j)) (d.form u)) := fun j =>
    isSmoothForm_wedgeOne _ (CircleLattice.smooth_closed_angularForm (d.contMDiff_circleMap j)
      (d.isWindingHom_circleMap j).2.1).1 (d.isSmoothForm_form u)
  simp only [← CechDeRham.integral_smul P.orientation (hs _)]
  rw [← CechDeRham.integral_sum P.orientation _ fun j _ => (hs j).const_smul _]
  refine congrArg _ (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, wedgeOne_apply, d.angularForm_circleMapIn_apply,
    Finset.smul_sum, smul_eq_mul, ContinuousLinearMap.mul_apply', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The datum in another basis.** -/
def changeBasis : P.Data b' where
  frame := d.frame
  isFrame := d.isFrame
  orientation_eq := d.orientation_eq
  exhaustion := d.exhaustion
  contMDiff_exhaustion := d.contMDiff_exhaustion
  exhaustion_pos_iff := d.exhaustion_pos_iff
  exhaustion_torusEnd := d.exhaustion_torusEnd
  endField := d.endField
  isEndField := d.isEndField
  isRotatedFlatRegion := d.isRotatedFlatRegion
  endCoord := d.endCoord
  endCoord_two := d.endCoord_two
  mfderiv_endMap := d.mfderiv_endMap
  dense_periods := d.dense_periods
  circleMap := d.circleMapIn b'
  contMDiff_circleMap l := (d.circleMapIn_spec b' l).1
  isWindingHom_circleMap l := (d.circleMapIn_spec b' l).2.1
  periods l := ∑ j, d.periods j * (b.coord j (b' l) : ℝ)
  angularForm_eq x hx i := by
    simp only [d.angularForm_circleMapIn_apply]
    rw [sum_sum_coord_mul b b']
    exact d.angularForm_eq x hx i
  exists_angularForm_eq i l := by
    choose a ha2 ha using fun j => d.exists_angularForm_eq i j
    refine ⟨fun k => ∑ j, (b'.coord l (b j) : ℝ) * a j k, by simp [ha2], fun y hy k => ?_⟩
    rw [d.angularForm_circleMapIn_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (ha j y hy k)
  strength := d.strength
  strength_pos := d.strength_pos
  form := d.form
  form_conjugate := d.form_conjugate
  form_eq := d.form_eq
  isSmoothForm_form := d.isSmoothForm_form
  integral_form := d.integral_form
  chamber h0 u hu := by
    have : CompactSpace P.carrier := P.compactSpace_of_numEnds_eq_zero h0
    rw [d.sum_mul_degree_circleMapIn b' hu, d.sum_mul_integral_circleMapIn b' u]
    exact d.chamber h0 u hu
  finite_form c := by
    refine (d.finite_form c).subset (image_mono fun u hu => ⟨hu.1, ?_⟩)
    exact (d.sum_mul_degree_circleMapIn b' hu.1).ge.trans hu.2
  reference := d.reference
  contMDiff_reference := d.contMDiff_reference
  reference_spinor := d.reference_spinor
  reference_equation := d.reference_equation
  regular := d.regular

/-- **The class of the datum is the same.** -/
theorem periods_changeBasis {α : P.H →+ ℤ} {c : ℝ}
    (h : ∀ j, d.periods j = c * (α (b j) : ℝ)) (l : Fin n') :
    (d.changeBasis b').periods l = c * (α (b' l) : ℝ) := by
  show ∑ j, d.periods j * (b.coord j (b' l) : ℝ) = _
  conv_rhs => rw [← b.sum_repr (b' l), map_sum]
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, map_zsmul, smul_eq_mul, Int.cast_mul, Basis.coord_apply]
  ring

/-- **The classes of the monopoles against a centre are the same.** -/
theorem relClass_changeBasis {m : P.H} (hm : P.IsCentre m) (z : d.Zero) :
    (d.changeBasis b').relClass m z = d.relClass m z := by
  have hu := d.isEndField_zeroField z
  refine b'.ext_elem fun l => ?_
  show b'.coord l ((d.changeBasis b').fieldClass m (d.zeroField z)) =
    b'.coord l (d.fieldClass m (d.zeroField z))
  apply Int.cast_injective (α := ℝ)
  rw [hm.coord_fieldClass (d.changeBasis b') hu l]
  show IsTuraevClass.degree P.orientation d.isFrame (d.circleMapIn b' l) (d.zeroField z) - _ = _
  have hl : ∀ x : P.H, b'.coord l x = ∑ j, b.coord j x * b'.coord l (b j) := fun x => by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [Basis.coord_apply]
  rw [d.degree_circleMapIn b' hu, hl m, hl (d.fieldClass m (d.zeroField z)), Int.cast_sum,
    Int.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, Int.cast_mul, hm.coord_fieldClass d hu j]
  ring

end Data

end TorusManifold

end SeibergWitten.TorsionSide

end
