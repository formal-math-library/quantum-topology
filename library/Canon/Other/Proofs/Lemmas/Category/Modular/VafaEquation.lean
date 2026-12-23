import Canon.Other.Proofs.Lemmas.Category.Modular.Lantern

/-!
# The Vafa equation between the twists of a pre-modular category

The determinant of the lantern relation on the morphisms from a simple object into a triple tensor
product of simple objects gives a multiplicative equation between twists whose exponents are
products of fusion multiplicities.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The determinant of the twist of the first factor on the morphisms from `R`, by classes. -/
theorem det_rightComp_twist_whiskerRight_eq_prod (P Z R : C) :
    LinearMap.det (Linear.rightComp k R ((RibbonCategory.twist P).hom ▷ Z)) =
      ∏ s : SimpleClass C, twistScalar k s.rep ^
        (multiplicity k P s * Module.finrank k (R ⟶ s.rep ⊗ Z)) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct P
  rw [det_rightComp_twist_whiskerRight f e Z R]
  calc ∏ i, twistScalar k (f i) ^ Module.finrank k (R ⟶ f i ⊗ Z)
      = ∏ i, twistScalar k (SimpleClass.mk (f i)).rep ^
          Module.finrank k (R ⟶ (SimpleClass.mk (f i)).rep ⊗ Z) :=
        Finset.prod_congr rfl fun i _ => by
          have := hf i
          obtain ⟨a⟩ := SimpleClass.rep_mk (f i)
          rw [twistScalar_congr a, HomFinrank.finrank_hom_congr (Iso.refl R) (whiskerRightIso a Z)]
    _ = _ := by
      rw [← Finset.prod_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [multiplicity_eq_card k e, mul_comm, pow_mul, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

omit [IsAlgClosed k] [BraidedCategory C] [RibbonCategory C] in
/-- The dimension of the morphisms from `R` into a tensor product, by the classes in the first
factor. -/
theorem finrank_hom_tensor_eq_sum (P Z R : C) :
    Module.finrank k (R ⟶ P ⊗ Z) =
      ∑ s : SimpleClass C, multiplicity k P s * Module.finrank k (R ⟶ s.rep ⊗ Z) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct P
  rw [HomFinrank.finrank_hom_congr (Iso.refl R) (whiskerRightIso e Z ≪≫ rightDistributor f Z),
    HomFinrank.finrank_hom_biproduct]
  calc ∑ i, Module.finrank k (R ⟶ f i ⊗ Z)
      = ∑ i, Module.finrank k (R ⟶ (SimpleClass.mk (f i)).rep ⊗ Z) :=
        Finset.sum_congr rfl fun i _ => by
          have := hf i
          obtain ⟨a⟩ := SimpleClass.rep_mk (f i)
          rw [HomFinrank.finrank_hom_congr (Iso.refl R) (whiskerRightIso a Z)]
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [multiplicity_eq_card k e, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

omit [Finite (SimpleClass C)] in
/-- Postcomposition with the twist on the morphisms from a simple object is multiplication by
the twist of that object. -/
theorem det_rightComp_twist (T R : C) [Simple R] :
    LinearMap.det (Linear.rightComp k R (RibbonCategory.twist T).hom) =
      twistScalar k R ^ Module.finrank k (R ⟶ T) := by
  have h : (Linear.rightComp k R (RibbonCategory.twist T).hom : (R ⟶ T) →ₗ[k] (R ⟶ T)) =
      twistScalar k R • LinearMap.id := by
    refine LinearMap.ext fun φ => ?_
    change φ ≫ (RibbonCategory.twist T).hom = _
    rw [RibbonCategory.twist_naturality, twist_eq_smul (k := k) R]
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- Vafa's equation. -/
theorem vafa_equation (a b c r : SimpleClass C) :
    (twistScalar k a.rep * twistScalar k b.rep * twistScalar k c.rep * twistScalar k r.rep) ^
        (∑ p : SimpleClass C,
          multiplicity k (a.rep ⊗ b.rep) p * multiplicity k (p.rep ⊗ c.rep) r) =
      ∏ p : SimpleClass C, twistScalar k p.rep ^
        (multiplicity k (a.rep ⊗ b.rep) p * multiplicity k (p.rep ⊗ c.rep) r +
          multiplicity k (a.rep ⊗ c.rep) p * multiplicity k (p.rep ⊗ b.rep) r +
          multiplicity k (b.rep ⊗ c.rep) p * multiplicity k (p.rep ⊗ a.rep) r) := by
  set A := a.rep; set B := b.rep; set D := c.rep; set R := r.rep
  have hN : Module.finrank k (R ⟶ (A ⊗ B) ⊗ D) = ∑ p : SimpleClass C,
      multiplicity k (A ⊗ B) p * multiplicity k (p.rep ⊗ D) r :=
    (finrank_hom_tensor_eq_sum (A ⊗ B) D R).trans <| Finset.sum_congr rfl fun p _ => by
      rw [multiplicity_eq_finrank_hom k (p.rep ⊗ D) r]
  have hout : LinearMap.det (Linear.rightComp k R (innerTwistOuter A B D)) =
      ∏ p : SimpleClass C, twistScalar k p.rep ^
        (multiplicity k (A ⊗ D) p * multiplicity k (p.rep ⊗ B) r) := by
    have h : innerTwistOuter A B D =
        (α_ A B D ≪≫ whiskerLeftIso A (β_ B D) ≪≫ (α_ A D B).symm).hom ≫
          (RibbonCategory.twist (A ⊗ D)).hom ▷ B ≫
            (α_ A B D ≪≫ whiskerLeftIso A (β_ B D) ≪≫ (α_ A D B).symm).inv := by
      simp [innerTwistOuter]
    rw [h, det_rightComp_conj, det_rightComp_twist_whiskerRight_eq_prod]
    simp only [multiplicity_eq_finrank_hom]
    rfl
  have hright : LinearMap.det (Linear.rightComp k R (innerTwistRight A B D)) =
      ∏ p : SimpleClass C, twistScalar k p.rep ^
        (multiplicity k (B ⊗ D) p * multiplicity k (p.rep ⊗ A) r) := by
    have h : innerTwistRight A B D =
        (α_ A B D ≪≫ β_ A (B ⊗ D)).hom ≫
          (RibbonCategory.twist (B ⊗ D)).hom ▷ A ≫ (α_ A B D ≪≫ β_ A (B ⊗ D)).inv := by
      simp only [innerTwistRight, Iso.trans_hom, Iso.trans_inv, Category.assoc]
      rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
    rw [h, det_rightComp_conj, det_rightComp_twist_whiskerRight_eq_prod]
    simp only [multiplicity_eq_finrank_hom]
    rfl
  have key := congrArg (fun g => LinearMap.det (Linear.rightComp k R g))
    (lantern (k := k) A B D)
  have hcomp : ∀ g g' : (A ⊗ B) ⊗ D ⟶ (A ⊗ B) ⊗ D,
      (Linear.rightComp k R (g ≫ g') : (R ⟶ (A ⊗ B) ⊗ D) →ₗ[k] _) =
        (Linear.rightComp k R g').comp (Linear.rightComp k R g) := fun g g' =>
    LinearMap.ext fun φ => (Category.assoc φ g g').symm
  have hsmul : ∀ (x : k) (g : (A ⊗ B) ⊗ D ⟶ (A ⊗ B) ⊗ D),
      (Linear.rightComp k R (x • g) : (R ⟶ (A ⊗ B) ⊗ D) →ₗ[k] _) =
        x • Linear.rightComp k R g := fun x g =>
    LinearMap.ext fun φ => by simp [Linear.rightComp]
  simp only [hcomp, hsmul, LinearMap.det_smul, LinearMap.det_comp, det_rightComp_twist, hout,
    hright, det_rightComp_twist_whiskerRight_eq_prod, hN] at key
  rw [mul_pow, ← key, Finset.prod_mul_distrib.symm, Finset.prod_mul_distrib.symm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [pow_add, pow_add]
  simp only [multiplicity_eq_finrank_hom, A, B, D, R]
  ring

end Canon
