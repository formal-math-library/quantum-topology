import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Carrier
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim

/-!
# Frobenius–Perron dimensions in the centre

For a spherical fusion category whose centre is fusion the forgetful functor preserves
Frobenius–Perron dimensions, the dimension of the centre is the square of that of the category,
and the multiplicities `m W` of the unit in the simple objects `W` of the centre satisfy
`∑ m W * fpDim W = fpDimCategory` and `∑ (m W) ^ 2 = rank`.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The dimension of an object is the sum over the simple classes of their dimensions times the
ranks of the spaces of morphisms from them. -/
theorem fpDim_eq_sum_finrank [Fintype (SimpleClass C)] (X : C) :
    fpDim k X = ∑ s : SimpleClass C, (finrank k (s.rep ⟶ X) : ℝ) * fpDim k s.rep := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  rw [fpDim, BasedRing.fpDim_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [GrothendieckRing.repr_classOf, multiplicity_eq_finrank_hom, fpDim,
    GrothendieckRing.classOf_rep, Int.cast_natCast]

namespace DrinfeldCenter

variable [PivotalCategory C] [IsSpherical C]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {k} in
/-- Every object has an object of the centre which corepresents the morphisms to underlying
objects and whose underlying object is the sum of its conjugates by the simple objects. -/
theorem exists_induced [Fintype (SimpleClass C)] (X : C) :
    ∃ Y : DrinfeldCenter C, (∀ Z : DrinfeldCenter C, finrank k (Y ⟶ Z) = finrank k (X ⟶ Z.1)) ∧
      ∃ (n : ℕ) (t : Fin n ≃ SimpleClass C),
        Nonempty (Y.1 ≅ ⨁ fun a => ((t a).rep ⊗ X) ⊗ ((t a).repᘁ : C)) := by
  have := simple_unit k (C := C)
  have h := isSplittingFamily_simpleRep k (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  have hδ := fun j : SimpleClass C => rightQuantumTrace_pivotalIso_inv (k := k) j.rep
  have hδ0 := fun j : SimpleClass C => qdim_simple_ne_zero (k := k) j.rep
  have hu : qdim k (SimpleClass.mk (𝟙_ C)).rep •
      leftQuantumTrace (PivotalCategory.pivotalIso (SimpleClass.mk (𝟙_ C)).rep).hom = 𝟙 (𝟙_ C) := by
    rw [show qdim k (SimpleClass.mk (𝟙_ C)).rep = 1 by
      rw [qdim, catDim_congr e, catDim_unit, endScalar_id], one_smul]
    exact (catDim_congr e).trans catDim_unit
  have H := isInduced_inductionObj h e (fun j => PivotalCategory.pivotalIso j.rep)
    (fun j : SimpleClass C => qdim k j.rep) X h1 hδ hδ0 hu
  exact ⟨_, fun Z => (H.homEquiv h1 hδ hu Z).finrank_eq, Fintype.card (SimpleClass C),
    (Fintype.equivFin _).symm, ⟨(biproduct.whiskerEquiv (Fintype.equivFin _).symm
      fun _ => Iso.refl _).symm⟩⟩

variable [IsFusionCategory k (DrinfeldCenter C)]

/-- The multiplicities in underlying objects are computed on the simple objects of the centre. -/
theorem finrank_hom_fst_eq_sum [Fintype (SimpleClass (DrinfeldCenter C))] (X : C)
    (Z : DrinfeldCenter C) :
    finrank k (X ⟶ Z.1) = ∑ W : SimpleClass (DrinfeldCenter C),
      multiplicity k Z W * finrank k (X ⟶ W.rep.1) := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  obtain ⟨Y, hY, -⟩ := exists_induced (k := k) X
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct Z
  rw [← hY, HomFinrank.finrank_hom_congr (Iso.refl Y) e, HomFinrank.finrank_hom_biproduct,
    ← Finset.sum_fiberwise Finset.univ fun i => SimpleClass.mk (f i)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [multiplicity_eq_card k e, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hY, ← (Finset.mem_filter.1 hi).2]
  exact HomFinrank.finrank_hom_congr (Iso.refl Y) (SimpleClass.rep_mk (f i)).some.symm

/-- The forgetful functor of the centre preserves the Frobenius–Perron dimension. -/
theorem fpDim_fst (Z : DrinfeldCenter C) : fpDim k Z.1 = fpDim k Z := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := DrinfeldCenter C) k
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  let b := GrothendieckRing.basis k (DrinfeldCenter C)
  let L : GrothendieckRing k (DrinfeldCenter C) →ₗ[ℤ] ℝ := b.constr ℤ fun W => fpDim k W.rep.1
  have hL : ∀ X : DrinfeldCenter C, L (GrothendieckRing.classOf k X) = fpDim k X.1 := fun X => by
    refine ((b.constr_apply_fintype ℤ _ _).trans ?_).trans (fpDim_eq_sum_finrank k X.1).symm
    calc ∑ W, b.equivFun (GrothendieckRing.classOf k X) W • fpDim k W.rep.1
        = ∑ W : SimpleClass (DrinfeldCenter C), ∑ s : SimpleClass C,
            (multiplicity k X W : ℝ) * ((finrank k (s.rep ⟶ W.rep.1) : ℝ) * fpDim k s.rep) :=
          Finset.sum_congr rfl fun W _ => by
            rw [Module.Basis.equivFun_apply, GrothendieckRing.repr_classOf, zsmul_eq_mul,
              Int.cast_natCast, ← Finset.mul_sum]
            exact congrArg (_ * ·) (fpDim_eq_sum_finrank k _)
      _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ => by
            rw [finrank_hom_fst_eq_sum k s.rep X, Nat.cast_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun W _ => by rw [Nat.cast_mul, mul_assoc]
  have hmul : ∀ x y, L (x * y) = L x * L y := fun x y => by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, b]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [GrothendieckRing.basis_mul_basis, hL]
    refine congrArg (_ • ·) ((fpDim_tensor k s.rep.1 t.rep.1).trans ?_)
    simp [L, b]
  let φ : GrothendieckRing k (DrinfeldCenter C) →+* ℝ :=
    { toFun := L
      map_one' := by
        rw [GrothendieckRing.one_eq_classOf, hL]
        exact fpDim_unit k
      map_mul' := hmul
      map_zero' := map_zero L
      map_add' := map_add L }
  rw [← hL Z]
  refine BasedRing.eq_fpDim_of_nonneg (GrothendieckRing.isFusionRing k (DrinfeldCenter C)) φ
    (fun W => ?_) _
  change 0 ≤ L (b W)
  rw [Module.Basis.constr_basis, fpDim_eq_sum_finrank]
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_fpDim_of_simple k s.rep))

/-- The sum over the simple objects of the centre of their dimensions, weighted by the
multiplicities of `X` in them, is the dimension of the category times that of `X`. -/
theorem sum_finrank_mul_fpDim [Fintype (SimpleClass (DrinfeldCenter C))] (X : C) :
    ∑ W : SimpleClass (DrinfeldCenter C), (finrank k (X ⟶ W.rep.1) : ℝ) * fpDim k W.rep =
      fpDimCategory k C * fpDim k X := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  obtain ⟨Y, hY, n, t, ⟨e⟩⟩ := exists_induced (k := k) X
  have hW : ∀ W : SimpleClass (DrinfeldCenter C),
      finrank k (X ⟶ W.rep.1) = finrank k (W.rep ⟶ Y) := fun W => by
    rw [← hY, GrothendieckRing.finrank_hom_comm]
  simp only [hW]
  rw [← fpDim_eq_sum_finrank, ← fpDim_fst, fpDim_congr k e, fpDim_biproduct, Finset.sum_congr rfl
    fun a _ => show fpDim k _ = fpDim k (t a).rep ^ 2 * fpDim k X by
      rw [fpDim_tensor, fpDim_tensor, fpDim_rightDual]; ring,
    ← Finset.sum_mul, fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype,
    Equiv.sum_comp t fun s => fpDim k s.rep ^ 2]

/-- The Frobenius–Perron dimension of the centre is the square of that of the category. -/
theorem fpDimCategory_eq_sq : fpDimCategory k (DrinfeldCenter C) = fpDimCategory k C ^ 2 := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := DrinfeldCenter C) k
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  calc fpDimCategory k (DrinfeldCenter C)
      = ∑ W : SimpleClass (DrinfeldCenter C), fpDim k W.rep *
          ∑ s : SimpleClass C, (finrank k (s.rep ⟶ W.rep.1) : ℝ) * fpDim k s.rep := by
        rw [fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl fun W _ => by rw [← fpDim_eq_sum_finrank, fpDim_fst, sq]
    _ = ∑ s : SimpleClass C, fpDimCategory k C * fpDim k s.rep ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sq, ← mul_assoc (fpDimCategory k C), ← sum_finrank_mul_fpDim k s.rep, Finset.sum_mul]
        exact Finset.sum_congr rfl fun W _ => by ring
    _ = _ := by
        rw [← Finset.mul_sum, sq (fpDimCategory k C), fpDimCategory_eq_finsum k C,
          finsum_eq_sum_of_fintype]

/-- The squares of the multiplicities of the unit in the simple objects of the centre add up to
the rank. -/
theorem sum_finrank_unit_sq [Fintype (SimpleClass (DrinfeldCenter C))] :
    ∑ W : SimpleClass (DrinfeldCenter C), finrank k (𝟙_ C ⟶ W.rep.1) ^ 2 = simpleRank C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  obtain ⟨Y, hY, n, t, ⟨e⟩⟩ := exists_induced (k := k) (𝟙_ C)
  have hterm : ∀ W : SimpleClass (DrinfeldCenter C),
      finrank k (𝟙_ C ⟶ W.rep.1) ^ 2 = multiplicity k Y W * finrank k (𝟙_ C ⟶ W.rep.1) :=
    fun W => (sq _).trans (congrArg (· * _) ((hY W.rep).symm.trans
      ((GrothendieckRing.finrank_hom_comm k _ _).trans (multiplicity_eq_finrank_hom k Y W).symm)))
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have hone : ∀ a, finrank k (𝟙_ C ⟶ ((t a).rep ⊗ 𝟙_ C) ⊗ ((t a).repᘁ : C)) = 1 := fun a => by
    have := GrothendieckRing.simple_rightDual k (t a).rep
    rw [HomFinrank.finrank_hom_congr (Iso.refl _) (whiskerRightIso (ρ_ _) _),
      HomFinrank.finrank_hom_unit_tensor (t a).rep ((t a).repᘁ) ((t a).repᘁ)]
    exact finrank_endomorphism_simple_eq_one k _
  rw [Finset.sum_congr rfl fun W _ => hterm W, ← finrank_hom_fst_eq_sum,
    HomFinrank.finrank_hom_congr (Iso.refl _) e, HomFinrank.finrank_hom_biproduct,
    Finset.sum_congr rfl fun a _ => hone a, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, simpleRank, Nat.card_eq_fintype_card, Fintype.card_congr t]

end DrinfeldCenter

end Canon
