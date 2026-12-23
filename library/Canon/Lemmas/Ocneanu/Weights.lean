/-
Averaging data for multifusion categories.
-/
import Canon.Lemmas.Ocneanu.ClassWeights
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.LeftRightDual

/-!
# Weights for a multifusion category

`TensorCat.Ocneanu.exists_averagingData`: a multifusion category over an algebraically closed
field of characteristic zero has averaging data whose natural endomorphism `zeta` is
invertible. The steps:

* `exists_averagingData_simple`: the representatives of the classes of simple objects, with
  their right duals (which are also left duals, `nonempty_exactPairing_rightDual`), form
  averaging data;
* `AveragingData.classSum_chi_ne_zero`: for such data the class sum of a member `S j` at its
  own class is not zero. A simple direct summand `U` of the unit object has the left character
  of `S j` (`exists_leftChar_idem_ne_zero`, `leftChar_eq_retractChar_of_ne_zero`); the members
  in the diagonal component of `U` are those whose left character and whose dual's left
  character are that of `U` (`componentSubcategory_iff_leftChar`); they are a system of
  representatives of the simple objects of the component, a fusion category, whose traces are
  the traces of the ambient category cut down to `U` (`component_rightTrace_hom`,
  `component_leftTrace_hom`); so the class sum is the global dimension of the component
  (`sum_leftTrace_mul_rightTrace_ne_zero_of_complete`);
* `AveragingData.exists_isIso_zeta` (in `ClassWeights`): the class weights.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory SquaredNorm Pivotal

universe w v u

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a fusion category over an algebraically closed field of characteristic zero, for a
finite family of simple objects that are pairwise non-isomorphic and contain an isomorphic
copy of every simple object, with any two-sided duals, the sum over the family of the products
of the scalars of the left and the right trace of the identity is not zero: it is the global
dimension. -/
theorem sum_leftTrace_mul_rightTrace_ne_zero_of_complete {ι : Type*} [Fintype ι]
    (S S' : ι → C) [∀ i, Simple (S i)] [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, ExactPairing (S' i) (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {dL dR : ι → k}
    (hL : ∀ i, leftTrace (S i) (S' i) (𝟙 (S i)) = dL i • 𝟙 (𝟙_ C))
    (hR : ∀ i, rightTrace (S i) (S' i) (𝟙 (S i)) = dR i • 𝟙 (𝟙_ C)) :
    ∑ i, dL i * dR i ≠ 0 := by
  classical
  rw [← globalDim_eq_sum_of_complete k S S' hinj hsurj hL hR]
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hne : ∀ a : SimpleClass C, Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) := fun a =>
    nonempty_iso_rightDual_rightDual k a.out
  have hsq : ∀ a : SimpleClass C, squaredNorm k a.out = squaredNormOf k (hne a).some := fun a =>
    squaredNorm_eq_squaredNormOf k a.out (hne a).some
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  simp_rw [hsq, squaredNormOf_eq]
  exact sum_endScalar_quantumTrace_mul_ne_zero k fun a => (hne a).some

end Fusion

section Retract

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k) in
/-- The character of the endomorphisms of the unit object attached to a direct summand `U` of
the unit object: the scalar of `U ⟶ 𝟙 ⟶ 𝟙 ⟶ U`. -/
noncomputable def retractChar {U : C} (R : Retract U (𝟙_ C)) (g : 𝟙_ C ⟶ 𝟙_ C) : k :=
  coeff k (R.i ≫ g ≫ R.r)

variable {U : C} (R : Retract U (𝟙_ C)) (hU : IsSplit k U) {B : C} (hB : IsSplit k B)

include hU hB

/-- A split object on which the idempotent of a split direct summand `U` of the unit object
does not act by zero has the character of `U` as its left character. -/
theorem leftChar_eq_retractChar_of_ne_zero (h : leftChar k B (R.r ≫ R.i) ≠ 0) :
    leftChar k B = retractChar k R := by
  have hidem : (R.r ≫ R.i) ≫ (R.r ≫ R.i) = R.r ≫ R.i := by
    rw [Category.assoc, R.retract_assoc]
  have h1 : leftChar k B (R.r ≫ R.i) = 1 := by
    have h2 := leftChar_comp hB (R.r ≫ R.i) (R.r ≫ R.i)
    rw [hidem] at h2
    exact (mul_right_cancel₀ h (by rw [one_mul]; exact h2)).symm
  funext g
  have h3 : (R.r ≫ R.i) ≫ g ≫ (R.r ≫ R.i) = retractChar k R g • (R.r ≫ R.i) := by
    have h4 : R.i ≫ g ≫ R.r = retractChar k R g • 𝟙 U := hU.eq_smul _
    calc (R.r ≫ R.i) ≫ g ≫ (R.r ≫ R.i) = R.r ≫ (R.i ≫ g ≫ R.r) ≫ R.i := by
          simp only [Category.assoc]
      _ = retractChar k R g • (R.r ≫ R.i) := by
          rw [h4]
          simp
  have h5 := congrArg (leftChar k B) h3
  rw [leftChar_comp hB, leftChar_comp hB, leftChar_smul hB, h1, one_mul, mul_one, mul_one] at h5
  exact h5

omit [MonoidalPreadditive C] [MonoidalLinear k C] hB in
/-- A split object whose left character is the character of a split direct summand of the unit
object: the idempotent of the summand acts on it as the identity. -/
theorem leftChar_idem_eq_one (h : leftChar k B = retractChar k R) :
    leftChar k B (R.r ≫ R.i) = 1 := by
  rw [h, retractChar]
  refine hU.coeff_eq ?_
  rw [Category.assoc, R.retract, Category.comp_id, R.retract, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] hU in
/-- An endomorphism `p` of the unit object acts as the identity on the left of a split object
exactly when the left character of the object is `1` on `p`. -/
theorem whiskerRight_eq_id_iff (p : 𝟙_ C ⟶ 𝟙_ C) :
    p ▷ B = 𝟙 (𝟙_ C ⊗ B) ↔ leftChar k B p = 1 := by
  constructor
  · intro h
    refine hB.coeff_eq ?_
    rw [leftAct, h]
    simp
  · intro h
    have h1 := leftAct_eq_smul hB p
    rw [h, one_smul, leftAct] at h1
    rw [← cancel_epi (λ_ B).inv, ← cancel_mono (λ_ B).hom]
    simpa using h1

omit hU [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A split object with a split dual lies in the component of `p` and `q` exactly when the
left character of the object is `1` on `p` and the left character of the dual is `1` on
`q`. -/
theorem componentSubcategory_iff_leftChar (B' : C) [ExactPairing B B'] (hB' : IsSplit k B')
    (p q : 𝟙_ C ⟶ 𝟙_ C) :
    componentSubcategory p q B ↔ leftChar k B p = 1 ∧ leftChar k B' q = 1 := by
  constructor
  · intro h
    exact ⟨(whiskerRight_eq_id_iff hB p).1 h.1, (whiskerRight_eq_id_iff hB' q).1
      (componentSubcategory_of_exactPairing_left B B' h).1⟩
  · rintro ⟨h1, h2⟩
    have h' : componentSubcategory q (𝟙 (𝟙_ C)) B' :=
      ⟨(whiskerRight_eq_id_iff hB' q).2 h2, by simp⟩
    exact ⟨(whiskerRight_eq_id_iff hB p).2 h1,
      (componentSubcategory_of_exactPairing_right B B' h').2⟩

omit hU [MonoidalLinear k C] in
/-- Some idempotent of a decomposition of the unit object does not act by zero on a given
split object. -/
theorem exists_leftChar_idem_ne_zero {I : Type*} [Fintype I] {S : I → C}
    (D : Decomp S (𝟙_ C)) : ∃ i a, leftChar k B (D.π i a ≫ D.ι i a) ≠ 0 := by
  by_contra hcon
  have hcon' : ∀ i a, leftChar k B (D.π i a ≫ D.ι i a) = 0 := fun i a =>
    by_contra fun h => hcon ⟨i, a, h⟩
  have h1 := leftChar_id hB
  rw [← D.total, leftChar_sum hB] at h1
  simp_rw [leftChar_sum hB, hcon'] at h1
  simp at h1

end Retract

section ComponentTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The right trace in a diagonal component, for the pairings of the component induced by
pairings of the ambient category. -/
theorem component_rightTrace_hom
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X.obj Y.obj] [ExactPairing Y.obj X.obj] :
    (@rightTrace _ _ _ X Y (componentExactPairing R X Y) (componentExactPairing R Y X)
      (𝟙 X)).hom = R.i ≫ rightTrace X.obj Y.obj (𝟙 X.obj) ≫ R.r := by
  unfold rightTrace
  change (R.i ≫ η_ X.obj Y.obj) ≫ (𝟙 X.obj ▷ Y.obj) ≫ (ε_ Y.obj X.obj ≫ R.r) = _
  simp

/-- The left trace in a diagonal component, for the pairings of the component induced by
pairings of the ambient category. -/
theorem component_leftTrace_hom
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X.obj Y.obj] [ExactPairing Y.obj X.obj] :
    (@leftTrace _ _ _ X Y (componentExactPairing R X Y) (componentExactPairing R Y X)
      (𝟙 X)).hom = R.i ≫ leftTrace X.obj Y.obj (𝟙 X.obj) ≫ R.r := by
  unfold leftTrace
  change (R.i ≫ η_ Y.obj X.obj) ≫ (Y.obj ◁ 𝟙 X.obj) ≫ (ε_ X.obj Y.obj ≫ R.r) = _
  simp

end ComponentTrace

section Bridge

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C] (d : AveragingData k C)

/-- **The class sums of a multifusion category.** For averaging data of a multifusion category
over an algebraically closed field of characteristic zero whose members are simple and contain
an isomorphic copy of every simple object, the class sum of a member at its own class is not
zero: it is the global dimension of the diagonal component of a simple direct summand of the
unit object, a fusion category. -/
theorem AveragingData.classSum_chi_ne_zero (hsimple : ∀ i, Simple (d.S i))
    (hcomplete : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ d.S i)) (j : d.I) :
    d.classSum (d.chi j) (d.chi j) ≠ 0 := by
  classical
  let _ := IsMultitensor.rigidCategory k C
  -- a simple direct summand of the unit object whose idempotent acts on `S j`
  obtain ⟨Dec⟩ := d.decomp (𝟙_ C)
  obtain ⟨i₀, a₀, h0⟩ := exists_leftChar_idem_ne_zero (d.frame.split j) Dec
  obtain ⟨R, hR⟩ : ∃ R : Retract (d.S i₀) (𝟙_ C), R.r ≫ R.i = Dec.π i₀ a₀ ≫ Dec.ι i₀ a₀ :=
    ⟨⟨Dec.ι i₀ a₀, Dec.π i₀ a₀, by rw [Dec.ι_π, if_pos rfl]⟩, rfl⟩
  rw [← hR] at h0
  have hU : IsSplit k (d.S i₀) := d.frame.split i₀
  have hχj : d.chi j = retractChar k R :=
    leftChar_eq_retractChar_of_ne_zero R hU (d.frame.split j) h0
  have hmem : ∀ i, componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i) ↔
      d.chi i (R.r ≫ R.i) = 1 ∧ leftChar k (d.S' i) (R.r ≫ R.i) = 1 := fun i =>
    componentSubcategory_iff_leftChar (d.frame.split i) (d.S' i) (d.frame'.split i) _ _
  have hχ : ∀ i, componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i) →
      d.chi i = retractChar k R := fun i hi =>
    leftChar_eq_retractChar_of_ne_zero R hU (d.frame.split i)
      (by rw [show leftChar k (d.S i) (R.r ≫ R.i) = 1 from ((hmem i).1 hi).1]; exact one_ne_zero)
  -- its diagonal component, a fusion category
  have hF : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    isFusion_component k R (hsimple i₀)
  let _ : RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    componentRigidCategory R
  -- the members of the frame in the component
  let SJ : {i : d.I // componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i)} →
      (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := fun i => ⟨d.S i.1, i.2⟩
  let SJ' : {i : d.I // componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i)} →
      (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := fun i =>
    ⟨d.S' i.1, componentSubcategory_of_exactPairing_left (d.S i.1) (d.S' i.1) i.2⟩
  have hsJ : ∀ i, Simple (SJ i) := fun i =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k _ (SJ i)).2 (hsimple i.1)
  let pJ : ∀ i, ExactPairing (SJ i) (SJ' i) := fun i => componentExactPairing R (SJ i) (SJ' i)
  let qJ : ∀ i, ExactPairing (SJ' i) (SJ i) := fun i => componentExactPairing R (SJ' i) (SJ i)
  have hinj : ∀ i i', Nonempty (SJ i ≅ SJ i') → i = i' := by
    rintro i i' ⟨φ⟩
    apply Subtype.ext
    by_contra hne
    have h1 := d.frame.disjoint i.1 i'.1 hne φ.hom.hom
    have h2 := congrArg InducedCategory.Hom.hom φ.hom_inv_id
    rw [ObjectProperty.FullSubcategory.comp_hom, h1, Limits.zero_comp] at h2
    exact (d.frame.split i.1).id_ne_zero h2.symm
  have hsurj : ∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
      Simple X → ∃ i, Nonempty (X ≅ SJ i) := by
    intro X hX
    have hX' : Simple X.obj := (SemisimpleAbelian.simple_fullSubcategory_iff k _ X).1 hX
    obtain ⟨i, ⟨φ⟩⟩ := hcomplete X.obj hX'
    exact ⟨⟨i, ObjectProperty.prop_of_iso _ φ X.property⟩, ⟨ObjectProperty.isoMk _ φ⟩⟩
  have h1 : IsSplit k (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
    isSplit_unit k
  have key := sum_leftTrace_mul_rightTrace_ne_zero_of_complete k SJ SJ' hinj hsurj
    (fun i => h1.eq_smul (leftTrace (SJ i) (SJ' i) (𝟙 (SJ i))))
    (fun i => h1.eq_smul (rightTrace (SJ i) (SJ' i) (𝟙 (SJ i))))
  -- the traces of the component are the traces of the ambient category
  have hdR : ∀ i, coeff k (rightTrace (SJ i) (SJ' i) (𝟙 (SJ i))) = d.rdim i.1 := by
    intro i
    have h2 := congrArg InducedCategory.Hom.hom
      (h1.eq_smul (rightTrace (SJ i) (SJ' i) (𝟙 (SJ i))))
    rw [component_rightTrace_hom] at h2
    have h3 : retractChar k R (rightTrace (d.S i.1) (d.S' i.1) (𝟙 (d.S i.1))) =
        coeff k (rightTrace (SJ i) (SJ' i) (𝟙 (SJ i))) := hU.coeff_eq h2
    rw [← h3, AveragingData.rdim, hχ i.1 i.2]
  have hdL : ∀ i, coeff k (leftTrace (SJ i) (SJ' i) (𝟙 (SJ i))) = d.chi j (d.ltr i.1) := by
    intro i
    have h2 := congrArg InducedCategory.Hom.hom
      (h1.eq_smul (leftTrace (SJ i) (SJ' i) (𝟙 (SJ i))))
    rw [component_leftTrace_hom] at h2
    have h3 : retractChar k R (leftTrace (d.S i.1) (d.S' i.1) (𝟙 (d.S i.1))) =
        coeff k (leftTrace (SJ i) (SJ' i) (𝟙 (SJ i))) := hU.coeff_eq h2
    rw [← h3, hχj]
    rfl
  -- the class sum is the sum over the component
  have hsum : d.classSum (d.chi j) (d.chi j) =
      ∑ i : {i : d.I // componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i)},
        d.rdim i.1 * d.chi j (d.ltr i.1) := by
    rw [d.classSum_eq_sum_filter, ← Finset.sum_subtype (Finset.univ.filter fun i =>
      componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (d.S i)) (by simp)
      fun i => d.rdim i * d.chi j (d.ltr i)]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, (hχ i hi.2).trans hχj.symm⟩
    · intro i hi hi'
      rw [Finset.mem_filter] at hi
      by_contra hne
      have hl : leftChar k (d.S j) (d.ltr i) ≠ 0 := right_ne_zero_of_mul hne
      have h2 : leftChar k (d.S j) = leftChar k (d.S' i) :=
        leftChar_eq_of_leftChar_leftTrace_ne_zero (d.frame.split j) (d.S i) (d.S' i)
          (d.frame'.split i) hl
      apply hi'
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, (hmem i).2 ⟨?_, ?_⟩⟩
      · exact leftChar_idem_eq_one R hU (hi.2.trans hχj)
      · exact leftChar_idem_eq_one R hU (h2.symm.trans hχj)
  rw [hsum]
  refine fun h => key ?_
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdL, hdR, mul_comm]

end Bridge

section Frame

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A decomposition into members of a family `X` is a decomposition into members of a family
`X'` whose members are isomorphic to those of `X` up to a permutation of the indices. -/
def decompCongr {I : Type*} [Fintype I] {X X' : I → C} {V : C} (D : Decomp X V) (σ : I ≃ I)
    (e : ∀ i, X' i ≅ X (σ i)) : Decomp X' V where
  m i := D.m (σ i)
  ι i a := (e i).hom ≫ D.ι (σ i) a
  π i a := D.π (σ i) a ≫ (e i).inv
  ι_π i a b := by
    rw [Category.assoc, ← Category.assoc (D.ι (σ i) a), D.ι_π]
    split_ifs <;> simp
  total := by
    calc ∑ i, ∑ a, (D.π (σ i) a ≫ (e i).inv) ≫ (e i).hom ≫ D.ι (σ i) a
        = ∑ i, ∑ a, D.π (σ i) a ≫ D.ι (σ i) a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          simp
      _ = ∑ i, ∑ a, D.π i a ≫ D.ι i a := σ.sum_comp fun i => ∑ a, D.π i a ≫ D.ι i a
      _ = 𝟙 V := D.total

variable (k) [IsAlgClosed k] [MonoidalCategory C] [IsMultifusion k C]

omit [IsAlgClosed k] in
include k in
/-- In a multifusion category the right dual of a simple object is also a left dual. -/
theorem nonempty_exactPairing_rightDual [RightRigidCategory C] (X : C) [Simple X] :
    Nonempty (ExactPairing (Xᘁ : C) X) := by
  obtain ⟨Z, ⟨p⟩⟩ := IsMultitensor.exists_leftDual k X
  obtain ⟨e⟩ := IsMultifusion.nonempty_iso_of_exactPairing k X (Xᘁ : C) Z
  exact ⟨exactPairingCongrLeft e⟩

/-- **The frame of a multifusion category.** In a multifusion category over an algebraically
closed field the representatives of the classes of simple objects, with their right duals as
two-sided duals, form averaging data (with zero weights). -/
theorem exists_averagingData_simple :
    ∃ d : AveragingData k C, (∀ i, Simple (d.S i)) ∧
      ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ d.S i) := by
  classical
  let _ := IsMultitensor.rigidCategory k C
  let _ := IsLocallyFinite.toAbelian k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → IsSplit k X := fun X _ =>
    isSplit_of_bijective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X)
  have hS' : ∀ a : SimpleClass C, Simple (a.outᘁ : C) := fun a =>
    IsMultitensor.simple_of_exactPairing k a.out (a.outᘁ : C)
  have hD : ∀ V : C, Nonempty (Decomp (fun a : SimpleClass C => a.out) V) := fun V =>
    (nonempty_decomposition_out k V).elim fun D => Decomp.nonempty_of_decomposition D
  let σ : SimpleClass C ≃ SimpleClass C := (SimpleClass.dual_involutive k).toPerm
  have e : ∀ a : SimpleClass C, Nonempty ((a.outᘁ : C) ≅ (σ a).out) := fun a =>
    ⟨(SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C)).some.symm⟩
  exact ⟨{
    I := SimpleClass C
    S := fun a => a.out
    S' := fun a => (a.outᘁ : C)
    pairing := fun a => inferInstance
    pairing' := fun a => (nonempty_exactPairing_rightDual k a.out).some
    frame := ⟨fun a => hsplit a.out inferInstance, fun a b hab f =>
      SimpleClass.homOrthogonal_out.eq_zero hab f⟩
    frame' := ⟨fun a => hsplit _ (hS' a), fun a b hab f =>
      (Pivotal.homOrthogonal_dual (X := fun a : SimpleClass C => a.out)
        (X' := fun a => (a.outᘁ : C)) SimpleClass.homOrthogonal_out).eq_zero hab f⟩
    decomp := hD
    decomp' := fun V => (hD V).elim fun D => ⟨decompCongr D σ fun a => (e a).some⟩
    w := 0
    link := by
      intros
      simp }, fun a : SimpleClass C => SimpleClass.simple_out a,
    fun X hX => SimpleClass.exists_nonempty_iso_out X hX⟩

end Frame

/-- **Weights for a multifusion category**.  A multifusion category over
an algebraically closed field of characteristic zero has averaging data whose natural
endomorphism `zeta` is invertible. -/
theorem exists_averagingData (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C] :
    ∃ d : AveragingData k C, ∀ B : C, IsIso (d.zeta B) := by
  obtain ⟨d, hsimple, hcomplete⟩ := exists_averagingData_simple k (C := C)
  exact d.exists_isIso_zeta fun j => d.classSum_chi_ne_zero k hsimple hcomplete j

end TensorCat.Ocneanu
