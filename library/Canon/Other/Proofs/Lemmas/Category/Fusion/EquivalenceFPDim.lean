import Canon.Other.Proofs.Category.TensorEquivalence
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.Category.Semisimple.SmallModel

/-!
# Tensor equivalences preserve rank and Frobenius–Perron dimension

An additive monoidal functor between fusion categories preserves Frobenius–Perron dimensions; an
equivalence moreover puts the classes of simple objects in bijection. A tensor category that is
tensor equivalent to a fusion category is one.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v v' u u'

/-- An equivalence of categories puts the classes of simple objects in bijection,
sending a class to that of the image. -/
theorem exists_simpleClassEquiv {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {D : Type u'}
    [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D) [F.IsEquivalence] :
    ∃ e : SimpleClass C ≃ SimpleClass D, ∀ s, Nonempty ((e s).rep ≅ F.obj s.rep) := by
  have hS : ∀ s : SimpleClass C, Simple (F.obj s.rep) := fun s => simple_obj F s.rep
  let f : SimpleClass C → SimpleClass D := fun s => SimpleClass.mk (F.obj s.rep) (hX := hS s)
  have hf : ∀ s, Nonempty ((f s).rep ≅ F.obj s.rep) := fun s =>
    haveI := hS s
    SimpleClass.rep_mk (F.obj s.rep)
  refine ⟨Equiv.ofBijective f ⟨fun s t h => ?_, fun t => ?_⟩, hf⟩
  · obtain ⟨a⟩ := hf s
    obtain ⟨b⟩ := hf t
    rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep t, SimpleClass.mk_eq_mk_iff]
    exact ⟨F.preimageIso (a.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ b)⟩
  · have hF : Simple (F.objPreimage t.rep) := (simple_obj_iff F _).1
      (Simple.of_iso (F.objObjPreimageIso t.rep))
    refine ⟨SimpleClass.mk (F.objPreimage t.rep), ?_⟩
    have := hS (SimpleClass.mk (F.objPreimage t.rep))
    refine Eq.trans (SimpleClass.mk_eq_mk_iff.2
      ⟨F.mapIso (SimpleClass.rep_mk (F.objPreimage t.rep)).some ≪≫ F.objObjPreimageIso t.rep⟩)
      (SimpleClass.mk_rep t)

/-- A category tensor equivalent to a fusion category is a fusion category. -/
theorem TensorEquivalent.isFusionCategory {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusionCategory k C] {D : Type u'} [Category.{v'} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    (h : TensorEquivalent k C D) : IsFusionCategory k D := by
  obtain ⟨F, _, _, _, _⟩ := h
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := isSemisimpleCategory_of_isEquivalence F
  let f : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) := fun X Y =>
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  refine { finiteDimensional_hom := fun X Y => ?_, finite_simpleClass := ?_
           finrank_end_unit := ?_ }
  · have := IsMultifusionCategory.finiteDimensional_hom (k := k) (F.objPreimage X) (F.objPreimage Y)
    exact Module.Finite.equiv ((f _ _).trans
      (Linear.homCongr k (F.objObjPreimageIso X) (F.objObjPreimageIso Y)))
  · exact Finite.of_equiv _ (exists_simpleClassEquiv F).choose
  · rw [← ((f (𝟙_ C) (𝟙_ C)).trans (Linear.homCongr k (Functor.Monoidal.εIso F).symm
      (Functor.Monoidal.εIso F).symm)).finrank_eq]
    exact IsFusionCategory.finrank_end_unit

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [IsFusionCategory k D]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- An additive monoidal functor between fusion categories preserves Frobenius–Perron
dimensions. -/
theorem fpDim_functor_obj (F : C ⥤ D) [F.Monoidal] [F.Additive] (X : C) :
    fpDim k (F.obj X) = fpDim k X := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := D) k
  let := Fintype.ofFinite (SimpleClass D)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  let b := GrothendieckRing.basis k C
  let L : GrothendieckRing k C →ₗ[ℤ] ℝ := b.constr ℤ fun s => fpDim k (F.obj s.rep)
  have hL : ∀ X : C, L (GrothendieckRing.classOf k X) = fpDim k (F.obj X) := fun X => by
    obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
    rw [GrothendieckRing.classOf_congr k e, GrothendieckRing.classOf_biproduct, map_sum,
      fpDim_congr k (F.mapIso e ≪≫ F.mapBiproduct f), fpDim_biproduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GrothendieckRing.classOf_simple, Basis.constr_basis]
    exact fpDim_congr k (F.mapIso (SimpleClass.rep_mk (f i)).some)
  let φ : GrothendieckRing k C →+* ℝ :=
    { toFun := L
      map_one' := by
        rw [GrothendieckRing.one_eq_classOf, hL, ← fpDim_congr k (Functor.Monoidal.εIso F)]
        exact fpDim_unit k
      map_mul' := fun x y => by
        conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
        conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
        simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, b]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [GrothendieckRing.basis_mul_basis, hL,
          ← fpDim_congr k (Functor.Monoidal.μIso F s.rep t.rep)]
        refine congrArg (_ • ·) ((fpDim_tensor k (F.obj s.rep) (F.obj t.rep)).trans ?_)
        simp [L, b]
      map_zero' := map_zero L
      map_add' := map_add L }
  rw [← hL X]
  refine BasedRing.eq_fpDim_of_nonneg (GrothendieckRing.isFusionRing k C) φ (fun s => ?_) _
  change 0 ≤ L (b s)
  rw [Basis.constr_basis, fpDim, BasedRing.fpDim_eq_sum]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg ?_) ?_
  · rw [GrothendieckRing.repr_classOf]; exact Int.natCast_nonneg _
  · exact BasedRing.fpDim_basis_nonneg _ _

omit [IsAlgClosed k] [MonoidalLinear k C] [IsFusionCategory k C] [MonoidalLinear k D]
  [IsFusionCategory k D] [MonoidalPreadditive C] [MonoidalPreadditive D] [RigidCategory C]
  [RigidCategory D] in
/-- Tensor equivalent fusion categories have the same rank. -/
theorem TensorEquivalent.simpleRank_eq (h : TensorEquivalent k C D) :
    simpleRank C = simpleRank D := by
  obtain ⟨F, _, -, -, _⟩ := h
  exact Nat.card_congr (exists_simpleClassEquiv F).choose

/-- Tensor equivalent fusion categories have the same Frobenius–Perron dimension. -/
theorem TensorEquivalent.fpDimCategory_eq (h : TensorEquivalent k C D) :
    fpDimCategory k C = fpDimCategory k D := by
  obtain ⟨F, _, _, -, _⟩ := h
  obtain ⟨e, he⟩ := exists_simpleClassEquiv F
  rw [fpDimCategory_eq_finsum, fpDimCategory_eq_finsum]
  refine (finsum_congr fun s => ?_).trans (finsum_comp_equiv e)
  rw [fpDim_congr k (he s).some, fpDim_functor_obj]

end Canon
