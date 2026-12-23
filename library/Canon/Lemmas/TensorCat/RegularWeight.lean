import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.FreeFunctorFPdim
import Canon.Lemmas.TensorCat.ImageMultiplicity
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# The weight of a tensor functor to a multifusion category

Let `F : C ⥤ M` be a tensor functor from a fusion category to a multifusion category over an
algebraically closed field such that every object of `M` that is not zero receives a non-zero
morphism from some `F x`.  The weight of an object `P` of `M` is
`w P = ∑ₓ FPdim x * dim Hom(F x, P)`; for the free module functor to the modules over an
algebra it is the Frobenius–Perron dimension of the underlying object.

* `TensorCat.regularWeight_map_tensor`: `w (F X ⊗ P) = FPdim X * w P`.
* `TensorCat.regularWeight_mul`: for a simple summand `U` of the unit object with idempotent
  `p`, `w (P ⊗ Q) * w U = w P * w Q` when `p` is the identity on the right of `P` and on the
  left of `Q`.  Both sides are, as functions of a simple `P`, eigenvectors of one positive
  matrix for the eigenvalue `FPdim C`.
* `TensorCat.regularWeight_dual`: the weights of an object and of a dual of it are equal.
* `TensorCat.sum_regularWeight_sq_column`: the squares of the weights of the simple objects in
  the column of `U` add up to `FPdim C * w U`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module CategoryTheory.Semisimple

universe w v u v' u' v'' u''

namespace TensorCat

section

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [IsMultifusion k M] (F : C ⥤ M)

/-- The weight of an object for a functor from a fusion category: the multiplicities of its
morphisms from the images of the simple objects, weighted by their Frobenius–Perron
dimensions. -/
noncomputable def regularWeight (P : M) : ℝ :=
  ∑ᶠ a : SimpleClass C, FPdim a.out * (finrank k (F.obj a.out ⟶ P) : ℝ)

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalCategory M] [IsMultifusion k M] in
/-- The weight as a finite sum. -/
theorem regularWeight_eq_sum [Fintype (SimpleClass C)] (P : M) :
    regularWeight k F P =
      ∑ a : SimpleClass C, FPdim a.out * (finrank k (F.obj a.out ⟶ P) : ℝ) :=
  finsum_eq_sum_of_fintype _

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalCategory M] [IsMultifusion k M] in
/-- The weight is not negative. -/
theorem regularWeight_nonneg (P : M) : 0 ≤ regularWeight k F P :=
  finsum_nonneg fun _ => mul_nonneg (FrobeniusPerron.FPdim_nonneg _) (Nat.cast_nonneg _)

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalCategory M] [IsMultifusion k M] in
/-- Isomorphic objects have the same weight. -/
theorem regularWeight_of_iso {P Q : M} (e : P ≅ Q) :
    regularWeight k F P = regularWeight k F Q :=
  finsum_congr fun a => by
    rw [(Linear.homCongr k (Iso.refl (F.obj a.out)) e).finrank_eq]

/-- The weight of the image of an object under an additive functor is the sum of the weights
of the images of its simple summands. -/
theorem regularWeight_map_eq_sum {D : Type u''} [Category.{v''} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] [Fintype (SimpleClass D)]
    (G : D ⥤ M) [G.Additive] (Z : D) :
    regularWeight k F (G.obj Z) =
      ∑ z : SimpleClass D, (finrank k (z.out ⟶ Z) : ℝ) * regularWeight k F (G.obj z.out) := by
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [regularWeight_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finrank_hom_comm_multifusion k, finrank_map_hom_eq_sum k G Z (F.obj a.out)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [finrank_hom_comm_multifusion k (G.obj z.out) (F.obj a.out)]
  ring

/-- The weight of an object is the sum of the weights of its simple summands. -/
theorem regularWeight_eq_sum_out [Fintype (SimpleClass M)] (P : M) :
    regularWeight k F P =
      ∑ m : SimpleClass M, (finrank k (m.out ⟶ P) : ℝ) * regularWeight k F m.out :=
  regularWeight_map_eq_sum k F (𝟭 M) P

/-- The weight of a tensor product is the sum over the simple summands of the first factor. -/
theorem regularWeight_tensor_eq_sum_out [Fintype (SimpleClass M)] (W Q : M) :
    regularWeight k F (W ⊗ Q) =
      ∑ m : SimpleClass M, (finrank k (m.out ⟶ W) : ℝ) * regularWeight k F (m.out ⊗ Q) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  exact regularWeight_map_eq_sum k F (tensorRight Q) W

variable [F.Monoidal] [F.Additive]

/-- **Regularity.** Tensoring with the image of `X` multiplies the weight by `FPdim X`. -/
theorem regularWeight_map_tensor (X : C) (P : M) :
    regularWeight k F (F.obj X ⊗ P) = FPdim X * regularWeight k F P := by
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let _ : ExactPairing (F.obj X) (F.obj (Xᘁ)) := Functor.Monoidal.mapExactPairing F X Xᘁ
  have hsC := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have key : ∀ y : SimpleClass C, finrank k (F.obj y.out ⟶ F.obj X ⊗ P) =
      ∑ z : SimpleClass C, finrank k (y.out ⟶ X ⊗ z.out) * finrank k (F.obj z.out ⟶ P) := by
    intro y
    rw [← (tensorLeftHomLinearEquiv (k := k) (F.obj y.out) (F.obj X) (F.obj (Xᘁ)) P).finrank_eq,
      (Linear.homCongr k (Functor.Monoidal.μIso F (Xᘁ) y.out) (Iso.refl P)).finrank_eq,
      finrank_map_hom_eq_sum k F]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [finrank_hom_symm_of_split k hsC z.out,
      (tensorLeftHomLinearEquiv (k := k) y.out X Xᘁ z.out).finrank_eq]
  rw [regularWeight_eq_sum, regularWeight_eq_sum, Finset.mul_sum,
    Finset.sum_congr rfl fun y _ => by rw [key, Nat.cast_sum, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc]
  have h2 : ∑ y : SimpleClass C, FPdim y.out * (finrank k (y.out ⟶ X ⊗ z.out) : ℝ) =
      FPdim X * FPdim z.out := by
    rw [← FrobeniusPerron.FPdim_tensor k X z.out, FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [← h2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by push_cast; ring

variable (hF : ∀ P : M, ¬ IsZero P → ∃ a : SimpleClass C, finrank k (F.obj a.out ⟶ P) ≠ 0)

omit [F.Monoidal] [F.Additive] [IsAlgClosed k] [MonoidalCategory M] [IsMultifusion k M] in
include hF in
/-- An object that is not zero has positive weight. -/
theorem regularWeight_pos {P : M} (hP : ¬ IsZero P) : 0 < regularWeight k F P := by
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := hF P hP
  rw [regularWeight_eq_sum]
  exact Finset.sum_pos' (fun b _ => mul_nonneg (FrobeniusPerron.FPdim_nonneg _) (Nat.cast_nonneg _))
    ⟨a, Finset.mem_univ a, mul_pos (lt_of_lt_of_le one_pos
      (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _)))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))⟩

omit [F.Additive] in
/-- Dual objects have the same weight. -/
theorem regularWeight_dual (P P' : M) [ExactPairing P P'] :
    regularWeight k F P' = regularWeight k F P := by
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have hsC := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  let σ : SimpleClass C → SimpleClass C := SimpleClass.dual k
  have hσ : Function.Involutive σ := SimpleClass.dual_dual_of_split k hsC
  have key : ∀ a : SimpleClass C,
      finrank k (F.obj a.out ⟶ P') = finrank k (F.obj (σ a).out ⟶ P) := by
    intro a
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k (σ a)
    rw [show SimpleClass.dual k (σ a) = a from hσ a] at q
    let _ : ExactPairing (F.obj (σ a).out) (F.obj a.out) :=
      Functor.Monoidal.mapExactPairing F (σ a).out a.out
    rw [← (Linear.homCongr k (Iso.refl (F.obj a.out)) (ρ_ P')).finrank_eq,
      finrank_hom_comm_multifusion k,
      (tensorLeftHomLinearEquiv (k := k) (𝟙_ M) P P' (F.obj a.out)).finrank_eq,
      ← (tensorRightHomLinearEquiv (k := k) (𝟙_ M) (F.obj (σ a).out) (F.obj a.out) P).finrank_eq,
      (Linear.homCongr k (λ_ (F.obj (σ a).out)) (Iso.refl P)).finrank_eq]
  rw [regularWeight_eq_sum, regularWeight_eq_sum,
    ← Equiv.sum_comp hσ.toPerm fun a => FPdim a.out * (finrank k (F.obj a.out ⟶ P) : ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change FPdim a.out * _ = FPdim (σ a).out * _
  rw [key a, Function.Involutive.coe_toPerm, FrobeniusPerron.FPdim_dual_out k a]

omit [IsAlgClosed k] in
/-- An object on whose right the idempotent of a summand of the unit object acts as the
identity receives the same morphisms from `X` and from `X ⊗ U`. -/
theorem finrank_hom_tensor_retract {U : M} (R : Retract U (𝟙_ M)) {N : M}
    (hN : componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i) N) (X : M) :
    finrank k (N ⟶ X ⊗ U) = finrank k (N ⟶ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let _ : ExactPairing U U := retractExactPairing R
  rw [← (tensorRightHomLinearEquiv (k := k) N U U X).finrank_eq]
  exact (Linear.homCongr k
    (⟨N ◁ R.i ≫ (ρ_ N).hom, (ρ_ N).inv ≫ N ◁ R.r,
      componentSubcategory_rightUnitor_hom_inv R N,
      componentSubcategory_rightUnitor_inv_hom R hN⟩ : N ⊗ U ≅ N) (Iso.refl X)).finrank_eq

include hF in
/-- **Multiplicativity over a simple summand of the unit object.**  If the idempotent of a
simple summand `U` of the unit object acts as the identity on the right of `P` and on the left
of `Q`, then `w (P ⊗ Q) * w U = w P * w Q`. -/
theorem regularWeight_mul {U : M} (R : Retract U (𝟙_ M)) [Simple U]
    {p q : 𝟙_ M ⟶ 𝟙_ M} {P Q : M} (hP : componentSubcategory p (R.r ≫ R.i) P)
    (hQ : componentSubcategory (R.r ≫ R.i) q Q) :
    regularWeight k F (P ⊗ Q) * regularWeight k F U =
      regularWeight k F P * regularWeight k F Q := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let := IsMultitensor.rigidCategory k M
  have := IsLocallyFinite.hasKernels k M
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinM : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  let K : ObjectProperty M := componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i)
  let J : Type _ := {m : SimpleClass M // K m.out}
  have hPK : K P := ⟨id_whiskerRight _ _, hP.2⟩
  have hUK : K U := ⟨id_whiskerRight _ _, (componentSubcategory_retract R).2⟩
  let u : J := ⟨SimpleClass.mk U,
    K.prop_of_iso (SimpleClass.nonempty_out_mk_iso U).some.symm hUK⟩
  have hJne : Nonempty J := ⟨u⟩
  -- the matrix
  let T : J → J → ℝ := fun m' m =>
    ∑ x : SimpleClass C, FPdim x.out * (finrank k (m.1.out ⟶ F.obj x.out ⊗ m'.1.out) : ℝ)
  let S : ℝ := ∑ x : SimpleClass C, FPdim x.out * FPdim x.out
  have hT : ∀ m' m, 0 < T m' m := fun m' m => by
    have h1 : ¬ IsZero (m.1.out ⊗ (m'.1.out)ᘁ) :=
      componentSubcategory_tensor_not_isZero R m.2
        (componentSubcategory_of_exactPairing_left m'.1.out (m'.1.out)ᘁ m'.2)
        (Simple.not_isZero _) fun h0 => Simple.not_isZero m'.1.out (by
          rw [IsZero.iff_id_eq_zero]
          have hz := ExactPairing.evaluation_coevaluation m'.1.out (m'.1.out)ᘁ
          have hid : 𝟙 ((m'.1.out)ᘁ ⊗ m'.1.out) = 0 := by
            rw [← id_whiskerRight, h0.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
          have he : ε_ m'.1.out (m'.1.out)ᘁ = 0 := by
            rw [← Category.id_comp (ε_ m'.1.out (m'.1.out)ᘁ), hid, zero_comp]
          rw [he, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
          calc 𝟙 m'.1.out = (λ_ m'.1.out).inv ≫ ((λ_ m'.1.out).hom ≫ (ρ_ m'.1.out).inv) ≫
                (ρ_ m'.1.out).hom := by simp
            _ = 0 := by rw [← hz, zero_comp, comp_zero])
    obtain ⟨x, hx⟩ := hF _ h1
    rw [← (tensorRightHomLinearEquiv (k := k) (F.obj x.out) m'.1.out (m'.1.out)ᘁ
      m.1.out).finrank_eq, finrank_hom_comm_multifusion k] at hx
    exact Finset.sum_pos' (fun y _ => mul_nonneg (FrobeniusPerron.FPdim_nonneg _)
        (Nat.cast_nonneg _))
      ⟨x, Finset.mem_univ x, mul_pos (lt_of_lt_of_le one_pos
        (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _)))
        (Nat.cast_pos.2 (Nat.pos_of_ne_zero hx))⟩
  -- the two eigenvectors
  have hsum : ∀ (N Z : M), K N → regularWeight k F (N ⊗ Z) =
      ∑ m : J, (finrank k (m.1.out ⟶ N) : ℝ) * regularWeight k F (m.1.out ⊗ Z) := by
    intro N Z hN
    rw [regularWeight_tensor_eq_sum_out k F N Z,
      ← Finset.sum_subtype (Finset.univ.filter fun m : SimpleClass M => K m.out) (by simp)
        fun m => (finrank k (m.out ⟶ N) : ℝ) * regularWeight k F (m.out ⊗ Z)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
    rw [show finrank k (m.out ⟶ N) = 0 from by_contra fun h => hm (Finset.mem_filter.2
      ⟨Finset.mem_univ _, prop_out_of_finrank_ne_zero k
        (componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i)) hsM hN m h⟩), Nat.cast_zero, zero_mul]
  have heig : ∀ (Z : M) (m' : J), ∑ m : J, T m' m * regularWeight k F (m.1.out ⊗ Z) =
      S * regularWeight k F (m'.1.out ⊗ Z) := by
    intro Z m'
    simp only [T, S, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hK : K (F.obj x.out ⊗ m'.1.out) := by
      refine ⟨id_whiskerRight _ _, ?_⟩
      rw [← cancel_mono (α_ _ _ _).hom, associator_naturality_right, m'.2.2,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    rw [mul_assoc (FPdim x.out), ← regularWeight_map_tensor k F x.out (m'.1.out ⊗ Z),
      ← regularWeight_of_iso k F (α_ (F.obj x.out) m'.1.out Z), hsum _ Z hK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hU : ∀ N : M, K N → regularWeight k F (N ⊗ U) = regularWeight k F N := fun N hN =>
    regularWeight_of_iso k F
      ⟨N ◁ R.i ≫ (ρ_ N).hom, (ρ_ N).inv ≫ N ◁ R.r,
        componentSubcategory_rightUnitor_hom_inv R N,
        componentSubcategory_rightUnitor_inv_hom R hN⟩
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_pos_of_eigen T hT S
    (fun m => regularWeight k F (m.1.out ⊗ Q)) (fun m => regularWeight k F (m.1.out ⊗ U))
    (fun m => regularWeight_nonneg k F _)
    (fun m => by
      rw [hU _ m.2]
      exact regularWeight_pos k F hF (Simple.not_isZero _))
    (heig Q) (heig U)
  have hcU : regularWeight k F Q = c * regularWeight k F U := by
    have e : u.1.out ≅ U := (SimpleClass.nonempty_out_mk_iso U).some
    have h1 := hc u
    rw [hU _ u.2, regularWeight_of_iso k F e,
      regularWeight_of_iso k F (whiskerRightIso e Q),
      regularWeight_of_iso k F (⟨R.i ▷ Q ≫ (λ_ Q).hom, (λ_ Q).inv ≫ R.r ▷ Q,
        componentSubcategory_leftUnitor_hom_inv R Q,
        componentSubcategory_leftUnitor_inv_hom R hQ⟩ : U ⊗ Q ≅ Q)] at h1
    exact h1
  rw [← hU P hPK, hsum P Q hPK, hsum P U hPK, hcU, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by
    rw [hc m]
    ring

/-- **The column of a summand of the unit object.**  The squares of the weights of the simple
objects on whose right the idempotent of `U` acts as the identity add up to
`FPdim C * w U`. -/
theorem sum_regularWeight_sq_column [Fintype (SimpleClass M)] {U : M}
    (R : Retract U (𝟙_ M))
    [DecidablePred fun m : SimpleClass M =>
      componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i) m.out] :
    ∑ m ∈ Finset.univ.filter
        (fun m : SimpleClass M => componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i) m.out),
      regularWeight k F m.out ^ 2 = FPdimCat k C * regularWeight k F U := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  let K : ObjectProperty M := componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i)
  have hK : ∀ X : M, K (X ⊗ U) := fun X => by
    refine ⟨id_whiskerRight _ _, ?_⟩
    rw [← cancel_mono (α_ _ _ _).hom, associator_naturality_right,
      (componentSubcategory_retract R).2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  have h1 : ∀ a : SimpleClass C, FPdim a.out * FPdim a.out * regularWeight k F U =
      ∑ m ∈ Finset.univ.filter (fun m : SimpleClass M => K m.out),
        FPdim a.out * ((finrank k (F.obj a.out ⟶ m.out) : ℝ) * regularWeight k F m.out) := by
    intro a
    rw [mul_assoc, ← regularWeight_map_tensor k F a.out U,
      regularWeight_eq_sum_out k F (F.obj a.out ⊗ U), ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun m : SimpleClass M => K m.out)) fun m _ hm => ?_]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [finrank_hom_tensor_retract k R (Finset.mem_filter.1 hm).2,
        finrank_hom_comm_multifusion k]
    · rw [show finrank k (m.out ⟶ F.obj a.out ⊗ U) = 0 from by_contra fun h => hm
        (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          prop_out_of_finrank_ne_zero k (componentSubcategory (𝟙 (𝟙_ M)) (R.r ≫ R.i)) hsM (hK _)
            m h⟩), Nat.cast_zero, zero_mul]
  rw [FPdimCat, finsum_eq_sum_of_fintype, Finset.sum_mul]
  symm
  rw [Finset.sum_congr rfl fun a _ => by rw [pow_two, h1 a], Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_two, regularWeight_eq_sum k F m.out, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end

end TensorCat
