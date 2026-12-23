import Canon.Other.Proofs.Lemmas.Category.Fusion.Pivotalization.Fusion
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim

/-!
# Frobenius–Perron dimensions in the pivotalization

An object of the pivotalization has the Frobenius–Perron dimension of its underlying object, so
the pivotalization has twice the rank and twice the dimension of the fusion category.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.Pivotalization

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusionCategory k C]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

omit [IsAlgClosed k] [CharZero k] in
/-- The underlying object of a biproduct is the biproduct of the underlying objects. -/
theorem nonempty_obj_iso_biproduct {X : Pivotalization k C} {n : ℕ}
    {f : Fin n → Pivotalization k C} (e : X ≅ ⨁ f) :
    Nonempty (X.obj ≅ ⨁ fun i => (f i).obj) := by
  classical
  refine ⟨{ hom := biproduct.lift fun i => (e.hom ≫ biproduct.π f i).hom
            inv := biproduct.desc fun i => (biproduct.ι f i ≫ e.inv).hom
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · rw [biproduct.lift_desc]
    have h : ∑ i, (e.hom ≫ biproduct.π f i) ≫ biproduct.ι f i ≫ e.inv = 𝟙 X := by
      rw [show ∑ i, (e.hom ≫ biproduct.π f i) ≫ biproduct.ι f i ≫ e.inv =
          e.hom ≫ (∑ i, biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc],
        biproduct.total, Category.id_comp, e.hom_inv_id]
    have h' := congrArg Hom.hom h
    simpa only [sum_hom, comp_hom, id_hom] using h'
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
    rw [← comp_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rcases eq_or_ne i j with rfl | hij
    · simp only [biproduct.ι_π_self, id_hom]
    · rw [biproduct.ι_π_ne _ hij, biproduct.ι_π_ne _ hij]
      rfl

/-- The Frobenius–Perron dimension in the pivotalization is that of the underlying object. -/
theorem fpDim_eq_obj (X : Pivotalization k C) : fpDim k X = fpDim k X.obj := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := Pivotalization k C) k
  let := Fintype.ofFinite (SimpleClass (Pivotalization k C))
  let b := GrothendieckRing.basis k (Pivotalization k C)
  let L : GrothendieckRing k (Pivotalization k C) →ₗ[ℤ] ℝ :=
    b.constr ℤ fun s => fpDim k s.rep.obj
  have hL : ∀ X : Pivotalization k C, L (GrothendieckRing.classOf k X) = fpDim k X.obj :=
    fun X => by
    have := IsMultifusionCategory.toIsSemisimpleCategory k (C := Pivotalization k C)
    obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
    obtain ⟨e'⟩ := nonempty_obj_iso_biproduct e
    rw [GrothendieckRing.classOf_congr k e, GrothendieckRing.classOf_biproduct, map_sum,
      fpDim_congr k e', fpDim_biproduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GrothendieckRing.classOf_simple, Basis.constr_basis]
    obtain ⟨a⟩ := SimpleClass.rep_mk (f i)
    exact fpDim_congr k
      { hom := a.hom.hom
        inv := a.inv.hom
        hom_inv_id := congrArg Hom.hom a.hom_inv_id
        inv_hom_id := congrArg Hom.hom a.inv_hom_id }
  let φ : GrothendieckRing k (Pivotalization k C) →+* ℝ :=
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
    (GrothendieckRing.isFusionRing k (Pivotalization k C)) φ (fun s => ?_) _).symm
  change 0 ≤ L (b s)
  rw [Basis.constr_basis, fpDim]
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  rw [BasedRing.fpDim_eq_sum]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg ?_) ?_
  · rw [GrothendieckRing.repr_classOf]; exact Int.natCast_nonneg _
  · exact BasedRing.fpDim_basis_nonneg _ _

/-- The pivotalization has twice the rank of the fusion category. -/
theorem simpleRank_eq : simpleRank (Pivotalization k C) = 2 * simpleRank C := by
  obtain ⟨L, hS, -, hb⟩ := exists_bijective_simpleClass (k := k) (C := C)
  rw [simpleRank, ← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, simpleRank,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- The pivotalization has twice the Frobenius–Perron dimension of the fusion category. -/
theorem fpDimCategory_eq : fpDimCategory k (Pivotalization k C) = 2 * fpDimCategory k C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := Pivotalization k C) k
  let := Fintype.ofFinite (SimpleClass (Pivotalization k C))
  obtain ⟨L, hS, hobj, hb⟩ := exists_bijective_simpleClass (k := k) (C := C)
  have hterm : ∀ p, fpDim k (SimpleClass.mk (L p)).rep = fpDim k p.1.rep := fun p => by
    rw [fpDim_congr k (SimpleClass.rep_mk (L p)).some, fpDim_eq_obj, hobj]
  rw [fpDimCategory_eq_finsum, fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine (hb.sum_comp fun c => fpDim k c.rep ^ 2).symm.trans ?_
  simp only [hterm, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

end Canon.Pivotalization
