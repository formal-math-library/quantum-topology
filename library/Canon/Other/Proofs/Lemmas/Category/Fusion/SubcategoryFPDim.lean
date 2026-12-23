import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim

/-!
# Fusion subcategories given by classes of simple objects

In a fusion category a set of classes of simple objects which contains the unit, is closed under
the constituents of tensor products and under duals spans a fusion subcategory. The
Frobenius–Perron dimensions of a fusion subcategory are those of the ambient category, so an
integral category has integral fusion subcategories and the dimension of a subcategory is the sum
over its simple classes. A simple object of dimension one is invertible.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

noncomputable section

namespace Canon

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The objects all whose simple constituents have their class in a given set. -/
def constituentsIn (P : Set (SimpleClass C)) : ObjectProperty C := fun X =>
  ∀ s, s ∉ P → ∀ f : s.rep ⟶ X, f = 0

/-- An object has all its constituents in a set exactly when the classes of non-zero multiplicity
lie in the set. -/
theorem constituentsIn_iff_multiplicity (P : Set (SimpleClass C)) (X : C) :
    constituentsIn P X ↔ ∀ s, multiplicity k X s ≠ 0 → s ∈ P := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  refine forall_congr' fun s => ?_
  rw [multiplicity_eq_finrank_hom, not_imp_comm]
  exact imp_congr_left (not_congr (finrank_zero_iff_forall_zero (K := k)).symm)

variable (P : Set (SimpleClass C))

omit k [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsFusionCategory k C]
  [MonoidalPreadditive C] [RigidCategory C] [MonoidalCategory C] in
instance : (constituentsIn P).IsStableUnderRetracts where
  of_retract r h s hs f := by
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc, h s hs (f ≫ r.i), zero_comp]

omit k [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsFusionCategory k C]
  [MonoidalPreadditive C] [RigidCategory C] [MonoidalCategory C] in
instance : (constituentsIn P).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨p⟩ s hs f => p.isLimit.hom_ext fun j => by
    simpa using p.prop_diag_obj j s hs (f ≫ p.π.app j)⟩

include k in
/-- A simple object has its constituents in a set exactly when its class is in it. -/
theorem constituentsIn_simple_iff (X : C) [Simple X] :
    constituentsIn P X ↔ SimpleClass.mk X ∈ P := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  classical
  rw [constituentsIn_iff_multiplicity k]
  simp only [multiplicity_simple, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
    forall_eq']

/-- A set of simple classes containing the unit class and closed under duals and under the
constituents of products spans a fusion subcategory. -/
def TensorSubcategory.ofClasses (hone : constituentsIn P (𝟙_ C))
    (hmul : ∀ s ∈ P, ∀ t ∈ P, ∀ u, multiplicity k (s.rep ⊗ t.rep) u ≠ 0 → u ∈ P)
    (hdual : ∀ s ∈ P, GrothendieckRing.dualClass k s ∈ P) : TensorSubcategory C :=
  haveI := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  haveI : (constituentsIn P).IsMonoidal :=
    { prop_unit := hone
      prop_tensor := fun X Y hX hY => by
        classical
        rw [constituentsIn_iff_multiplicity k] at hX hY ⊢
        intro u hu
        obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
        obtain ⟨m, g, hg, ⟨e'⟩⟩ := exists_iso_biproduct Y
        have hfP : ∀ i, SimpleClass.mk (f i) ∈ P := fun i => hX _ (by
          rw [multiplicity_eq_card k e]
          exact Finset.card_ne_zero.2 ⟨i, by simp⟩)
        have hgP : ∀ j, SimpleClass.mk (g j) ∈ P := fun j => hY _ (by
          rw [multiplicity_eq_card k e']
          exact Finset.card_ne_zero.2 ⟨j, by simp⟩)
        have h0 : (GrothendieckRing.basis k C).repr
            (GrothendieckRing.classOf k (X ⊗ Y)) u ≠ 0 := by
          rw [GrothendieckRing.repr_classOf]; exact_mod_cast hu
        rw [GrothendieckRing.classOf_tensor, GrothendieckRing.classOf_congr k e,
          GrothendieckRing.classOf_congr k e', GrothendieckRing.classOf_biproduct,
          GrothendieckRing.classOf_biproduct, Finset.sum_mul_sum, map_sum,
          Finsupp.finsetSum_apply] at h0
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        rw [map_sum, Finsupp.finsetSum_apply] at hi
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        rw [GrothendieckRing.classOf_simple, GrothendieckRing.classOf_simple,
          GrothendieckRing.basis_mul_basis, GrothendieckRing.repr_classOf] at hj
        exact hmul _ (hfP i) _ (hgP j) u (by exact_mod_cast hj) }
  TensorSubcategory.ofRetracts (constituentsIn P)
    (fun X hX => by
      rw [constituentsIn_iff_multiplicity k] at hX ⊢
      intro s hs
      rw [GrothendieckRing.multiplicity_of_exactPairing k X Xᘁ] at hs
      exact GrothendieckRing.dualClass_dualClass k s ▸ hdual _ (hX _ hs))
    fun X hX => by
      rw [constituentsIn_iff_multiplicity k] at hX ⊢
      intro s hs
      rw [← GrothendieckRing.dualClass_dualClass k s,
        ← GrothendieckRing.multiplicity_of_exactPairing k (ᘁX) X] at hs
      exact GrothendieckRing.dualClass_dualClass k s ▸ hdual _ (hX _ hs)

/-- The simple objects of the subcategory spanned by a set of classes are those of these
classes. -/
theorem TensorSubcategory.ofClasses_prop_rep (hone : constituentsIn P (𝟙_ C))
    (hmul : ∀ s ∈ P, ∀ t ∈ P, ∀ u, multiplicity k (s.rep ⊗ t.rep) u ≠ 0 → u ∈ P)
    (hdual : ∀ s ∈ P, GrothendieckRing.dualClass k s ∈ P) (s : SimpleClass C) :
    (TensorSubcategory.ofClasses k P hone hmul hdual).prop s.rep ↔ s ∈ P :=
  (constituentsIn_simple_iff k P s.rep).trans (by rw [SimpleClass.mk_rep])

namespace TensorSubcategory

variable (S : TensorSubcategory C)

/-- The class in the ambient category of a simple class of a subcategory. -/
def ambientClass (s : SimpleClass S.prop.FullSubcategory) : SimpleClass C :=
  @SimpleClass.mk C _ _ s.rep.obj (S.simple_iff.1 inferInstance)

omit k [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsFusionCategory k C] in
/-- The simple classes of a subcategory inject into those of the ambient category, onto the
classes of its simple objects. -/
theorem ambientClass_injective : Function.Injective S.ambientClass := fun s t h => by
  have := S.simple_iff.1 (inferInstance : Simple s.rep)
  have := S.simple_iff.1 (inferInstance : Simple t.rep)
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
  rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep t, SimpleClass.mk_eq_mk_iff]
  exact ⟨S.prop.isoMk e⟩

omit k [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsFusionCategory k C] in
/-- The image of the simple classes of a subcategory. -/
theorem range_ambientClass : Set.range S.ambientClass = {s | S.prop s.rep} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    have := S.simple_iff.1 (inferInstance : Simple s.rep)
    exact S.prop.prop_of_iso (SimpleClass.rep_mk s.rep.obj).some.symm s.rep.property
  · intro ht
    have : Simple (⟨t.rep, ht⟩ : S.prop.FullSubcategory) := S.simple_iff.2 inferInstance
    refine ⟨SimpleClass.mk (⟨t.rep, ht⟩ : S.prop.FullSubcategory), ?_⟩
    obtain ⟨e⟩ := SimpleClass.rep_mk (⟨t.rep, ht⟩ : S.prop.FullSubcategory)
    have := S.simple_iff.1
      (inferInstance : Simple (SimpleClass.mk (⟨t.rep, ht⟩ : S.prop.FullSubcategory)).rep)
    exact ((SimpleClass.mk_eq_mk_iff (X := (SimpleClass.mk
      (⟨t.rep, ht⟩ : S.prop.FullSubcategory)).rep.obj) (Y := t.rep)).2
      ⟨S.prop.ι.mapIso e⟩).trans (SimpleClass.mk_rep t)

variable [IsFusionCategory k S.prop.FullSubcategory]

/-- The Frobenius–Perron dimension in a fusion subcategory is that in the ambient category. -/
theorem fpDim_eq_obj (X : S.prop.FullSubcategory) : fpDim k X = fpDim k X.obj := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := S.prop.FullSubcategory) k
  let := Fintype.ofFinite (SimpleClass S.prop.FullSubcategory)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := S.prop.FullSubcategory)
  let b := GrothendieckRing.basis k S.prop.FullSubcategory
  let L : GrothendieckRing k S.prop.FullSubcategory →ₗ[ℤ] ℝ :=
    b.constr ℤ fun s => fpDim k s.rep.obj
  have hL : ∀ X : S.prop.FullSubcategory, L (GrothendieckRing.classOf k X) = fpDim k X.obj :=
    fun X => by
    obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
    have e' : X.obj ≅ ⨁ fun i => (f i).obj :=
      S.prop.ι.mapIso e ≪≫ S.prop.ι.mapBiproduct f
    rw [GrothendieckRing.classOf_congr k e, GrothendieckRing.classOf_biproduct, map_sum,
      fpDim_congr k e', fpDim_biproduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GrothendieckRing.classOf_simple, Basis.constr_basis]
    exact fpDim_congr k (S.prop.ι.mapIso (SimpleClass.rep_mk (f i)).some)
  let φ : GrothendieckRing k S.prop.FullSubcategory →+* ℝ :=
    { toFun := L
      map_one' := by rw [GrothendieckRing.one_eq_classOf, hL]; exact fpDim_unit k
      map_mul' := fun x y => by
        conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
        conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
        simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, b]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [GrothendieckRing.basis_mul_basis, hL]
        refine congrArg (_ • ·) ((fpDim_tensor k s.rep.obj t.rep.obj).trans ?_)
        simp [L, b]
      map_zero' := map_zero L
      map_add' := map_add L }
  rw [← hL X]
  refine (BasedRing.eq_fpDim_of_nonneg
    (GrothendieckRing.isFusionRing k S.prop.FullSubcategory) φ (fun s => ?_) _).symm
  change 0 ≤ L (b s)
  rw [Basis.constr_basis]
  have := S.simple_iff.1 (inferInstance : Simple s.rep)
  exact zero_le_one.trans (one_le_fpDim_of_simple k _)

/-- A fusion subcategory of an integral fusion category is integral. -/
theorem isIntegralFusion (h : IsIntegralFusion k C) :
    IsIntegralFusion k S.prop.FullSubcategory := fun X => by
  rw [S.fpDim_eq_obj k]; exact h X.obj

open scoped Classical in
/-- The dimension of a fusion subcategory is the sum of the squared dimensions of the simple
classes of the ambient category which lie in it. -/
theorem fpDimCategory_eq_sum [Fintype (SimpleClass C)] :
    fpDimCategory k S.prop.FullSubcategory =
      ∑ s : SimpleClass C with S.prop s.rep, fpDim k s.rep ^ 2 := by
  have := IsMultifusionCategory.finite_simpleClass (C := S.prop.FullSubcategory) k
  let := Fintype.ofFinite (SimpleClass S.prop.FullSubcategory)
  have him : Finset.univ.image S.ambientClass =
      Finset.univ.filter fun s : SimpleClass C => S.prop s.rep := by
    ext t
    simpa using Set.ext_iff.1 S.range_ambientClass t
  rw [fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype, ← him,
    Finset.sum_image fun s _ t _ h => S.ambientClass_injective h]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := S.simple_iff.1 (inferInstance : Simple s.rep)
  rw [S.fpDim_eq_obj k, ambientClass, fpDim_congr k (SimpleClass.rep_mk s.rep.obj).some]

end TensorSubcategory

/-- An object of dimension one is simple, and one that receives the unit is the unit. -/
theorem nonempty_iso_unit_of_fpDim_eq_one {Z : C} (hd : fpDim k Z = 1) {f : 𝟙_ C ⟶ Z}
    (hf : f ≠ 0) : Nonempty (Z ≅ 𝟙_ C) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  obtain ⟨n, g, hg, ⟨e⟩⟩ := exists_iso_biproduct Z
  rw [fpDim_congr k e, fpDim_biproduct] at hd
  have hn : n ≤ 1 := by
    have h := Finset.card_nsmul_le_sum Finset.univ (fun j => fpDim k (g j)) 1
      fun j _ => one_le_fpDim_of_simple k (g j)
    rw [hd, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  interval_cases n
  · simp at hd
  · have hf' : f ≫ e.hom ≫ biproduct.π g 0 ≠ 0 := fun h => hf <| by
      rw [← cancel_mono e.hom]
      refine biproduct.hom_ext _ _ fun j => ?_
      obtain rfl := Fin.fin_one_eq_zero j
      simpa using h
    have := isIso_of_hom_simple hf'
    exact ⟨e ≪≫ biproductUniqueIso g ≪≫ (asIso (f ≫ e.hom ≫ biproduct.π g 0)).symm⟩

/-- A simple object of Frobenius–Perron dimension one is invertible. -/
theorem isInvertibleObject_of_fpDim_eq_one (X : C) [Simple X] (hd : fpDim k X = 1) :
    IsInvertibleObject X := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  refine ⟨Xᘁ, nonempty_iso_unit_of_fpDim_eq_one k (f := η_ X Xᘁ)
    (by rw [fpDim_tensor, fpDim_rightDual, hd, one_mul]) fun h => ?_, ?_⟩
  · refine id_nonzero X ?_
    have h' := congrArg (fun g => (λ_ X).inv ≫ g ≫ (ρ_ X).hom)
      (ExactPairing.evaluation_coevaluation X Xᘁ)
    simpa [h] using h'.symm
  · have hε : ε_ X Xᘁ ≠ 0 := fun h => id_nonzero X <| by
      have h' := congrArg (fun g => (λ_ X).inv ≫ g ≫ (ρ_ X).hom)
        (ExactPairing.evaluation_coevaluation X Xᘁ)
      simpa [h] using h'.symm
    have := epi_of_nonzero_to_simple hε
    obtain ⟨t, ht⟩ := exists_section_of_simple (ε_ X Xᘁ)
    exact nonempty_iso_unit_of_fpDim_eq_one k (f := t)
      (by rw [fpDim_tensor, fpDim_rightDual, hd, one_mul])
      fun h => id_nonzero (𝟙_ C) (by rw [← ht, h, zero_comp])

end Canon
