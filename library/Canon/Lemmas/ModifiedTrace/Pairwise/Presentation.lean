/-
The trace on the objects presented by a pairwise ambidextrous family.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Key

/-!
# The cyclic trace on presented objects

An object `P` is presented on the right by a family `A` when `𝟙 P` is a finite sum of composites
through objects `V ⊗ U` with `V` in `A`; it is presented on the left when it is one through
objects `U ⊗ V`. For a pairwise ambidextrous family the forms
`f ↦ ∑ d(V_i)⟨tr_r^{U_i} (i_i ≫ f ≫ p_i)⟩` of two right presentations satisfy
`t_P (a ≫ b) = t_Q (b ≫ a)` (`RightPresentation.trace_comp_comm`); in particular they do not depend
on the presentation.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

attribute [local instance] leftDualPairing

/-- A presentation of `P` through the objects `V ⊗ U` with `V` in `A`. -/
structure RightPresentation (A : ObjectProperty C) (P : C) where
  /-- The index of the summands. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The factors in the family. -/
  obj : Index → C
  mem : ∀ i, A (obj i)
  /-- The other factors. -/
  other : Index → C
  /-- The maps into `P`. -/
  inj : ∀ i, obj i ⊗ other i ⟶ P
  /-- The maps out of `P`. -/
  proj : ∀ i, P ⟶ obj i ⊗ other i
  sum_eq : ∑ i, proj i ≫ inj i = 𝟙 P

attribute [local instance] RightPresentation.fintype

/-- The form on the endomorphisms of `P` of a right presentation. -/
noncomputable def RightPresentation.trace {A : ObjectProperty C} (d : C → k) {P : C}
    (π : RightPresentation A P) (f : P ⟶ P) : k :=
  ∑ i, d (π.obj i) * endScalar k
    (Pivotal.rightPartialTrace (π.other i) (π.other i)ᘁ (π.inj i ≫ f ≫ π.proj i))

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

/-- For `c : V ⊗ U ⟶ S ⊗ U₂` and `e` in the other direction, `V`, `S` in the family:
`d(V)⟨tr_r^U (c ≫ e)⟩ = d(S)⟨tr_r^{U₂} (e ≫ c)⟩`. -/
theorem IsPairwiseAmbidextrous.key_cyclic (h : IsPairwiseAmbidextrous k A d) {V S : C} (hV : A V)
    (hS : A S) {U U₂ : C} (c : V ⊗ U ⟶ S ⊗ U₂) (e : S ⊗ U₂ ⟶ V ⊗ U) :
    d V * endScalar k (Pivotal.rightPartialTrace U Uᘁ (c ≫ e)) =
      d S * endScalar k (Pivotal.rightPartialTrace U₂ U₂ᘁ (e ≫ c)) := by
  have hk := h.key_right hS hV (W := U₂ ⊗ (Uᘁ : C))
    ((α_ S U₂ (Uᘁ : C)).inv ≫ Pivotal.bendDown (Uᘁ : C) e)
    (Pivotal.bendUp (Uᘁ : C) c ≫ (α_ S U₂ (Uᘁ : C)).hom)
  have hm : Pivotal.MatesAgree (U₂ ⊗ (Uᘁ : C)) (U ⊗ (U₂ᘁ : C)) (U₂ ⊗ (Uᘁ : C))
      ((U₂ ⊗ (Uᘁ : C))ᘁ : C) (𝟙 _) :=
    matesAgree_id_tensor (CenterInduction.matesAgree_id _ _) (matesAgree_id_rightDual U)
  have hl : Pivotal.rightPartialTrace (U₂ ⊗ (Uᘁ : C)) ((U₂ ⊗ (Uᘁ : C))ᘁ : C)
      (((α_ S U₂ (Uᘁ : C)).inv ≫ Pivotal.bendDown (Uᘁ : C) e) ≫
        Pivotal.bendUp (Uᘁ : C) c ≫ (α_ S U₂ (Uᘁ : C)).hom) =
      Pivotal.rightPartialTrace U₂ U₂ᘁ (e ≫ c) := by
    rw [← Pivotal.rightPartialTrace_eq_of_matesAgree _ _ _ hm, Pivotal.rightPartialTrace_tensor]
    congr 1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact Pivotal.rightPartialTrace_bendDown_comp_bendUp (Uᘁ : C) c e
  rw [hl, Category.assoc, Iso.hom_inv_id_assoc, Pivotal.bendUp_comp_bendDown] at hk
  exact hk.symm

/-- The forms of two right presentations are cyclic: `t_P (a ≫ b) = t_Q (b ≫ a)`. -/
theorem RightPresentation.trace_comp_comm (h : IsPairwiseAmbidextrous k A d) {P Q : C}
    (π : RightPresentation A P) (ρ : RightPresentation A Q) (a : P ⟶ Q) (b : Q ⟶ P) :
    π.trace d (a ≫ b) = ρ.trace d (b ≫ a) := by
  have hex : ∀ {X Y Z : C} (σ : RightPresentation A Y) (f : X ⟶ Y) (g : Y ⟶ Z),
      f ≫ g = ∑ j, (f ≫ σ.proj j) ≫ σ.inj j ≫ g := fun σ f g => by
    calc f ≫ g = f ≫ (∑ j, σ.proj j ≫ σ.inj j) ≫ g := by rw [σ.sum_eq, Category.id_comp]
      _ = _ := by simp [Preadditive.comp_sum, Preadditive.sum_comp]
  calc π.trace d (a ≫ b)
      = ∑ i, ∑ j, d (π.obj i) * endScalar k (Pivotal.rightPartialTrace (π.other i) (π.other i)ᘁ
          ((π.inj i ≫ a ≫ ρ.proj j) ≫ ρ.inj j ≫ b ≫ π.proj i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← TensorCat.endScalar_sum (h.simple (π.mem i)).bijective_algebraMap,
          ← Pivotal.rightPartialTrace_sum]
        congr 3
        rw [Category.assoc, ← Category.assoc (π.inj i) a, hex ρ (π.inj i ≫ a) (b ≫ π.proj i)]
        simp
    _ = ∑ i, ∑ j, d (ρ.obj j) * endScalar k (Pivotal.rightPartialTrace (ρ.other j) (ρ.other j)ᘁ
          ((ρ.inj j ≫ b ≫ π.proj i) ≫ π.inj i ≫ a ≫ ρ.proj j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          h.key_cyclic (π.mem i) (ρ.mem j) _ _
    _ = ρ.trace d (b ≫ a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← TensorCat.endScalar_sum (h.simple (ρ.mem j)).bijective_algebraMap,
          ← Pivotal.rightPartialTrace_sum]
        congr 3
        rw [Category.assoc, ← Category.assoc (ρ.inj j) b, hex π (ρ.inj j ≫ b) (a ≫ ρ.proj j)]
        simp

/-- The forms of all the right presentations of one object agree. -/
theorem RightPresentation.trace_eq (h : IsPairwiseAmbidextrous k A d) {P : C}
    (π ρ : RightPresentation A P) (f : P ⟶ P) : π.trace d f = ρ.trace d f := by
  simpa using π.trace_comp_comm h ρ (𝟙 P) f

omit [MonoidalLinear k C] in
/-- The form of a right presentation is linear. -/
theorem RightPresentation.trace_add (h : IsPairwiseAmbidextrous k A d) {P : C}
    (π : RightPresentation A P) (f g : P ⟶ P) :
    π.trace d (f + g) = π.trace d f + π.trace d g := by
  simp only [RightPresentation.trace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← TensorCat.endScalar_add (h.simple (π.mem i)).bijective_algebraMap,
    ← Pivotal.rightPartialTrace_add]
  simp

/-- The form of a right presentation commutes with scalars. -/
theorem RightPresentation.trace_smul (h : IsPairwiseAmbidextrous k A d) {P : C}
    (π : RightPresentation A P) (c : k) (f : P ⟶ P) : π.trace d (c • f) = c * π.trace d f := by
  simp only [RightPresentation.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pivotal.rightPartialTrace_smul, TensorCat.endScalar_smul
    (h.simple (π.mem i)).bijective_algebraMap, mul_left_comm]

/-- The presentation of a member of the family by itself and the unit object. -/
@[reducible] def RightPresentation.single {A : ObjectProperty C} {V : C} (hV : A V) :
    RightPresentation A V where
  Index := Unit
  obj _ := V
  mem _ := hV
  other _ := 𝟙_ C
  inj _ := (ρ_ V).hom
  proj _ := (ρ_ V).inv
  sum_eq := by simp

/-- The presentation of `P ⊗ W` from one of `P`. -/
@[reducible] def RightPresentation.tensorRight {A : ObjectProperty C} {P : C}
    (π : RightPresentation A P) (W : C) : RightPresentation A (P ⊗ W) where
  Index := π.Index
  fintype := π.fintype
  obj := π.obj
  mem := π.mem
  other i := π.other i ⊗ W
  inj i := (α_ _ _ _).inv ≫ π.inj i ▷ W
  proj i := π.proj i ▷ W ≫ (α_ _ _ _).hom
  sum_eq := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      ← sum_whiskerRight, π.sum_eq, id_whiskerRight]

/-- A presentation assembled from presentations of objects through which the identity
decomposes. -/
@[reducible] def RightPresentation.sum {A : ObjectProperty C} {P : C} {ι : Type} [Fintype ι]
    {Q : ι → C} (a : ∀ l, P ⟶ Q l) (b : ∀ l, Q l ⟶ P) (hab : ∑ l, a l ≫ b l = 𝟙 P)
    (π : ∀ l, RightPresentation A (Q l)) : RightPresentation A P where
  Index := Σ l, (π l).Index
  fintype := inferInstance
  obj i := (π i.1).obj i.2
  mem i := (π i.1).mem i.2
  other i := (π i.1).other i.2
  inj i := (π i.1).inj i.2 ≫ b i.1
  proj i := a i.1 ≫ (π i.1).proj i.2
  sum_eq := by
    rw [← hab, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Category.assoc]
    simp_rw [← Preadditive.comp_sum]
    congr 1
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, (π l).sum_eq, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The form of the assembled presentation is the sum of the forms of the summands. -/
theorem RightPresentation.trace_sum_eq {P : C} {ι : Type} [Fintype ι] {Q : ι → C}
    (a : ∀ l, P ⟶ Q l) (b : ∀ l, Q l ⟶ P) (hab : ∑ l, a l ≫ b l = 𝟙 P)
    (π : ∀ l, RightPresentation A (Q l)) (f : P ⟶ P) :
    (RightPresentation.sum a b hab π).trace d f = ∑ l, (π l).trace d (b l ≫ f ≫ a l) := by
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun l _ => ?_)
  simp [RightPresentation.trace]

omit [MonoidalLinear k C] in
/-- The form of `π.tensorRight W` is the form of `π` at the partial trace over `W`. -/
theorem RightPresentation.trace_tensorRight {P : C} (π : RightPresentation A P) (W : C)
    (f : P ⊗ W ⟶ P ⊗ W) :
    (π.tensorRight W).trace d f = π.trace d (Pivotal.rightPartialTrace W Wᘁ f) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (π.other i ⊗ W) _ _
      (matesAgree_id_tensor_rightDual (π.other i) W), Pivotal.rightPartialTrace_tensor]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right]

end ModifiedTrace
