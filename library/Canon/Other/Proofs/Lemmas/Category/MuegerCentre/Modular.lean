import Canon.Other.Proofs.Lemmas.Category.Fusion.Tensor
import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Canon.Other.Proofs.Category.Ribbon.Subcategory
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Cover
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Factorization

/-!
# Factorising a modular category over a modular subcategory

The closed strand of a modular subcategory, weighted by dimensions, absorbs the double braidings
with that subcategory inside any ambient pre-modular category; so the subcategory and its
centralizer generate, their tensor product is a Deligne product of ribbon categories, the
dimension is multiplicative, and the centralizer of a modular subcategory of a modular category is
modular.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing

namespace Canon

universe w v u

section Subcategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] (K : TensorSubcategory C)

omit [Linear k C] [MonoidalLinear k C] [IsFusionCategory k C] in
/-- Categorical dimensions in a tensor subcategory are those of the ambient category. -/
theorem catDim_fullSubcategory (X : K.prop.FullSubcategory) :
    (catDim X).hom = catDim X.obj := by
  rfl

/-- Dimensions in a tensor subcategory are those of the ambient category. -/
theorem qdim_fullSubcategory [HasScalarEnd_o k (𝟙_ K.prop.FullSubcategory)]
    (X : K.prop.FullSubcategory) : qdim k X = qdim k X.obj := by
  have h := congrArg (fun f => f.hom) (endScalar_smul_id (k := k) (catDim X))
  rw [show qdim k X.obj = endScalar k (catDim X.obj) from rfl, ← catDim_fullSubcategory K X, ← h]
  exact ((endScalar_eq_iff (k := k)).2 rfl).symm

omit [BraidedCategory C] [RibbonCategory C] in
/-- If the simple objects of the ambient category have only scalar endomorphisms, then so do
those of a tensor subcategory. -/
theorem hasScalarEnd_fullSubcategory [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    (X : K.prop.FullSubcategory) [Simple X] : HasScalarEnd_o k X := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have : Simple X.obj := K.simple_iff.1 inferInstance
  obtain ⟨e⟩ := SimpleClass.rep_mk X.obj
  refine ⟨⟨smul_left_injective k (id_nonzero X), fun f => ?_⟩⟩
  refine ⟨endScalar k (e.hom ≫ f.hom ≫ e.inv), K.prop.hom_ext ?_⟩
  change endScalar k (e.hom ≫ f.hom ≫ e.inv) • 𝟙 X.obj = f.hom
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Linear.comp_smul, Linear.smul_comp]
  simp

variable [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [IsFusionCategory k K.prop.FullSubcategory]
  [Finite (SimpleClass K.prop.FullSubcategory)]

/-- The strands of a fusion subcategory weighted by dimensions absorb its double braidings. -/
theorem loopSum_comp_monodromy_of_subcategory (U : C) (hU : K.prop U) (V : C) :
    letI := fun i : SimpleClass K.prop.FullSubcategory => pivotalPairing i.rep.obj
    U ◁ loopSum (fun i : SimpleClass K.prop.FullSubcategory => i.rep.obj)
        (fun i => (i.rep.objᘁ : C)) (fun i => qdim k i.rep.obj) V ≫
          (β_ U V).hom ≫ (β_ V U).hom =
      U ◁ loopSum (fun i : SimpleClass K.prop.FullSubcategory => i.rep.obj)
        (fun i => (i.rep.objᘁ : C)) (fun i => qdim k i.rep.obj) V := by
  let _ := fun i : SimpleClass K.prop.FullSubcategory => pivotalPairing i.rep.obj
  have := fun i : SimpleClass K.prop.FullSubcategory => hasScalarEnd_fullSubcategory k K i.rep
  have hs := isSplittingFamily_simpleRep k (C := K.prop.FullSubcategory)
  have hD := isSplittingFamily_rightDual k (C := K.prop.FullSubcategory)
  refine whiskerLeft_loopSum_comp_monodromy (sum_smul_loopLeft_eq_whiskerLeft_of_pairing
    (s := fun i : SimpleClass K.prop.FullSubcategory => i.rep.obj)
    (D := fun i : SimpleClass K.prop.FullSubcategory => (i.rep.objᘁ : C))
    (fun i j h f => congrArg (fun g => g.hom) (hs.eq_zero i j h (ObjectProperty.homMk f)))
    (fun i f => (hs.exists_smul i (ObjectProperty.homMk f)).imp fun c h =>
      congrArg (fun g => g.hom) h)
    (fun i j h f => congrArg (fun g => g.hom) (hD.eq_zero i j h (ObjectProperty.homMk f)))
    (fun i f => (hD.exists_smul i (ObjectProperty.homMk f)).imp fun c h =>
      congrArg (fun g => g.hom) h)
    (fun W => (β_ W V).hom ≫ (β_ V W).hom) (fun f => whiskerRight_comp_monodromy f V) U
    (fun i => exists_dual_decomposition_fullSubcategory hs
      (K.prop_tensor _ _ i.rep.property hU))
    (fun j => exists_dual_decomposition_fullSubcategory hD
      (K.prop_tensor _ _ hU (K.prop_rightDual _ j.rep.property)))
    (fun i => qdim k i.rep.obj) (fun i j => LinearMap.mk₂ k (fun a b => scalarTrace k U (a ≫ b))
      (fun a a' b => by simp) (fun r a b => by simp) (fun a b b' => by simp)
      (fun r a b => by simp)) (fun i j p q r h => ?_) fun i j p q r h => ?_)
  · rw [LinearMap.mk₂_apply, ← scalarTrace_id k j.rep.obj, ← smul_eq_mul, ← map_smul, ← h,
      scalarTrace_comm k q p, ← scalarTrace_leftPartialTrace k i.rep.obj, ← loopLeft_pivotal]
    simp [loopLeft]
  · rw [LinearMap.mk₂_apply, ← qdim_rightDual (k := k) i.rep.obj, ← scalarTrace_id k,
      ← smul_eq_mul, ← map_smul, ← h, scalarTrace_comm k q p,
      ← scalarTrace_rightPartialTrace k (j.rep.objᘁ : C), ← loopRight_pivotal]
    simp [loopRight]

/-- A fusion subcategory of non-zero dimension with trivial Müger centre and its centralizer
reach every simple object of a pre-modular category. -/
theorem exists_tensor_hom_of_sum_qdim_sq_ne_zero
    (hK : HasTrivialMuegerCentre K.prop.FullSubcategory)
    (hdim : ∑ i : SimpleClass K.prop.FullSubcategory, qdim k i.rep.obj ^ 2 ≠ 0) (Z : C)
    (hZ : Simple Z) :
    ∃ X V : C, K.prop X ∧ K.centralizer.prop V ∧ ∃ g : X ⊗ V ⟶ Z, g ≠ 0 := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  let _ := fun i : SimpleClass K.prop.FullSubcategory => pivotalPairing i.rep.obj
  have : Simple (𝟙_ K.prop.FullSubcategory) := K.simple_iff.2 (inferInstanceAs (Simple (𝟙_ C)))
  obtain ⟨e₀⟩ := SimpleClass.rep_mk (𝟙_ K.prop.FullSubcategory)
  let u := SimpleClass.mk (𝟙_ K.prop.FullSubcategory)
  let e : u.rep.obj ≅ 𝟙_ C := K.prop.ι.mapIso e₀
  have hu : qdim k u.rep.obj = 1 := by rw [qdim_congr (k := k) e, qdim_tensorUnit]
  refine exists_ne_zero_tensor_hom K (fun i => qdim k i.rep.obj) (u := u) hK
    (fun i => i.rep.property) (fun i => K.prop_rightDual _ i.rep.property)
    (fun i => K.simple_iff.1 inferInstance) e
    (fun i ⟨e'⟩ => SimpleClass.eq_of_iso (K.prop.isoMk (e' ≪≫ e.symm))) (fun A => ?_)
    (loopSum_comp_monodromy_of_subcategory k K) hdim ?_ Z
  · have h1 : η_ (u.rep.objᘁ : C) u.rep.obj ≫ ε_ u.rep.obj (u.rep.objᘁ : C) = 𝟙 (𝟙_ C) := by
      calc _ = rightCatTrace (𝟙 u.rep.obj) := by
            simp only [rightCatTrace, rightQuantumTrace, Category.comp_id]
            change (η_ (u.rep.objᘁ : C) ((u.rep.objᘁ)ᘁ : C) ≫
              (u.rep.objᘁ : C) ◁ (PivotalCategory.pivotalIso u.rep.obj).inv) ≫ _ = _
            rw [Category.assoc]
        _ = 𝟙 _ := by
            rw [← IsSpherical.trace_eq, catTrace_id,
              ← endScalar_smul_id (k := k) (catDim u.rep.obj), ← qdim, hu, one_smul]
    rw [hu, one_smul, loopLeft]
    simp [← comp_whiskerRight_assoc, h1]
  · rw [← endScalar_smul_id (k := k)
      (loopSum (fun i : SimpleClass K.prop.FullSubcategory => i.rep.obj) _ _ (𝟙_ C))]
    congr 1
    have h : ∀ f : 𝟙_ C ⟶ 𝟙_ C, endScalar k f = scalarTrace k (𝟙_ C) f := fun f => by
      conv_rhs => rw [← endScalar_smul_id (k := k) f, map_smul, scalarTrace_id, qdim_tensorUnit]
      simp
    rw [h, loopSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, loopLeft_pivotal, scalarTrace_leftPartialTrace, sq, smul_eq_mul]
    exact congrArg _ (hopfLinkScalar_unit_right (k := k) i.rep.obj)

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- If the products of splitting families of a subcategory and of its centralizer split a
pre-modular category, the sum of the squared dimensions is multiplicative. -/
theorem sphericalDim_eq_mul [Finite (SimpleClass C)] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {s : ι → C} {t : ι' → C} (h : IsSplittingFamily k fun p : ι × ι' => s p.1 ⊗ t p.2) :
    sphericalDim k C = (∑ i, qdim k (s i) ^ 2) * ∑ j, qdim k (t j) ^ 2 := by
  let F : ι × ι' → SimpleClass C := fun p =>
    haveI := h.simple p
    SimpleClass.mk (s p.1 ⊗ t p.2)
  have hF : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun c => ?_⟩
    · by_contra hne
      have := h.simple p
      have := h.simple q
      exact (h.isEmpty_iso hne).false (SimpleClass.mk_eq_mk_iff.1 hpq).some
    · obtain ⟨p, ⟨e⟩⟩ := h.exists_iso_of_simple c.rep
      have := h.simple p
      exact ⟨p, ((SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩).trans c.mk_rep : _)⟩
  rw [sphericalDim, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective F hF _ _ fun p => ?_).symm
  have := h.simple p
  rw [qdim_congr (k := k) (SimpleClass.rep_mk (s p.1 ⊗ t p.2)).some, qdim_tensor, mul_pow]

end Subcategory

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

/-- The centralizer of a modular subcategory of a split modular category is modular and split,
and the tensor product is a Deligne product of ribbon categories. -/
theorem isRibbonDeligneProduct_of_isModularCategory (K : TensorSubcategory C)
    [IsModularCategory k K.prop.FullSubcategory] :
    IsModularCategory k K.centralizer.prop.FullSubcategory ∧
      (∀ s : SimpleClass K.centralizer.prop.FullSubcategory, HasScalarEnd_o k s.rep) ∧
      IsRibbonDeligneProduct k (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := K.prop.FullSubcategory)
  have := K.centralizer.isFusionCategory k
  have := IsMultifusionCategory.finite_simpleClass (k := k)
    (C := K.centralizer.prop.FullSubcategory)
  have := fun i : SimpleClass K.prop.FullSubcategory => hasScalarEnd_fullSubcategory k K i.rep
  have hsplit := fun i : SimpleClass K.centralizer.prop.FullSubcategory =>
    hasScalarEnd_fullSubcategory k K.centralizer i.rep
  obtain ⟨hdK, hK⟩ := (isUnit_sMatrix_iff k).1
    (IsModularCategory.isUnit_sMatrix (k := k) (C := K.prop.FullSubcategory))
  obtain ⟨hdC, hC⟩ := (isUnit_sMatrix_iff k).1 (IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  have hdK' : ∑ i : SimpleClass K.prop.FullSubcategory, qdim k i.rep.obj ^ 2 ≠ 0 := by
    simpa only [qdim_fullSubcategory] using hdK
  have hcover := exists_tensor_hom_of_sum_qdim_sq_ne_zero k K hK hdK'
  have hs := isSplittingFamily_simpleRep k (C := K.prop.FullSubcategory)
  have ht := isSplittingFamily_simpleRep k (C := K.centralizer.prop.FullSubcategory)
  refine ⟨{ isUnit_sMatrix := (isUnit_sMatrix_iff k).2 ⟨?_, ?_⟩ }, hsplit, ?_⟩
  · intro h0
    refine hdC ((sphericalDim_eq_mul k (s := fun i : SimpleClass K.prop.FullSubcategory =>
      i.rep.obj) (t := fun i : SimpleClass K.centralizer.prop.FullSubcategory => i.rep.obj)
      (isSplittingFamily_tensor K hK hs ht hcover)).trans ?_)
    simp only [← qdim_fullSubcategory k K.centralizer, h0, mul_zero]
  · exact (hasTrivialMuegerCentre_iff_centralizer K hcover).1 hC
  · refine ⟨isDeligneProduct_tensor K hK hs ht hcover, fun X Y => μ_comp_map_braiding K X Y,
      fun X => ?_, IsFusionCategory.isTensorCategory k _, IsFusionCategory.isTensorCategory k _,
      IsFusionCategory.isTensorCategory k _⟩
    have h : (β_ X.1.obj X.2.obj).hom ≫ (β_ X.2.obj X.1.obj).hom = 𝟙 _ :=
      (X.2.property X.1.obj X.1.property).symm
    change ((RibbonCategory.twist X.1.obj).hom ⊗ₘ (RibbonCategory.twist X.2.obj).hom) =
      (RibbonCategory.twist (X.1.obj ⊗ X.2.obj)).hom
    rw [RibbonCategory.twist_tensor, reassoc_of% h]

end Modular

end Canon
