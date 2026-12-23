import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim

/-!
# A free functor with a dimension count preserves the Frobenius–Perron dimension

Let `C` and `D` be fusion categories over an algebraically closed field, `F : C ⥤ D` a functor
and `U` a map from the objects of `D` to those of `C` with

* `dim Hom(F X, M) = dim Hom(X, U M)` (as for a left adjoint `F` of a functor `U`),
* `F X ⊗ F Y ≅ F (X ⊗ (A ⊗ Y))` for `A = U 𝟙`,
* `U M` is not zero when `M` is not zero.

Then `TensorCat.FPdimCat_eq_of_free`: `FPdim D = FPdim C`.  The model is the free bimodule
functor `X ↦ A ⊗ X ⊗ A` to the bimodules over an algebra `A`, with `U` the underlying object.

Write `d` for Frobenius–Perron dimensions and `n(x, m) = dim Hom(F x, m)` for classes `x`, `m`
of simple objects of `C` and of `D`.  Then `d(U m) = ∑ x, n(x, m) d(x)` and
`d(F x) = ∑ m, n(x, m) d(m)`, and the proof has three steps.

1. `d(F X) = d(A) d(X)`: the tensor formula and the fusion rule of `C` give
   `d(F X) * ∑ w, d(w) d(F w) = d(X) d(A) * ∑ y, d(y) d(F y)`, and the sum is positive.
2. `d(U m) = d(A) d(m)`: the matrix `T(m₀, m) = ∑ x, d(x) dim Hom(m₀, F x ⊗ m)` has positive
   entries, and `m ↦ d(U m)` and `m ↦ d(m)` are eigenvectors of it for the eigenvalue
   `d(A) FPdim C`; two such eigenvectors are proportional
   (`TensorCat.exists_eq_mul_of_pos_of_eigen`), and the factor is read off at the unit object.
3. `d(A) FPdim D = ∑ m, d(m) d(U m) = ∑ x, d(x) d(F x) = d(A) FPdim C`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module CategoryTheory.Semisimple

namespace TensorCat

section Counting

variable (k : Type w) [Field k] [IsAlgClosed k] {E : Type u} [Category.{v} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [IsFusion k E]

/-- `∑ m, dim Hom(W, Y ⊗ m) * FPdim m = FPdim Y * FPdim W`, the sum over the classes `m` of
simple objects of a fusion category. -/
theorem sum_finrank_hom_tensor_out_mul_FPdim [Fintype (SimpleClass E)] (W Y : E) :
    ∑ m : SimpleClass E, (finrank k (W ⟶ Y ⊗ m.out) : ℝ) * FPdim m.out = FPdim Y * FPdim W := by
  let := IsMultitensor.rigidCategory k E
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := E)
  have h : ∀ m : SimpleClass E,
      finrank k (W ⟶ Y ⊗ m.out) = finrank k (m.out ⟶ (Yᘁ : E) ⊗ W) := fun m => by
    rw [← (tensorLeftHomLinearEquiv (k := k) W Y Yᘁ m.out).finrank_eq,
      finrank_hom_symm_of_split k hsplit]
  rw [Finset.sum_congr rfl fun m _ => by rw [h m],
    ← FrobeniusPerron.FPdim_eq_sum_finrank_mul k, FrobeniusPerron.FPdim_tensor k]
  congr 1
  exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k Y Yᘁ

/-- `dim Hom(W, Y ⊗ Z) = ∑ m, dim Hom(m, Z) * dim Hom(W, Y ⊗ m)`, the sum over the classes
`m` of simple objects of a fusion category. -/
theorem finrank_hom_tensor_eq_sum_out [Fintype (SimpleClass E)] (W Y Z : E) :
    finrank k (W ⟶ Y ⊗ Z) =
      ∑ m : SimpleClass E, finrank k (m.out ⟶ Z) * finrank k (W ⟶ Y ⊗ m.out) := by
  let := IsMultitensor.rigidCategory k E
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := E)
  rw [← (tensorLeftHomLinearEquiv (k := k) W Y Yᘁ Z).finrank_eq,
    finrank_hom_eq_sum_simpleClass k hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(tensorLeftHomLinearEquiv (k := k) W Y Yᘁ m.out).finrank_eq, mul_comm]

end Counting

section Free

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D]

omit [CharZero k] in
/-- Let `F : C ⥤ D` be a functor between fusion categories with an object map `U` back such
that `Hom(F X, M)` and `Hom(X, U M)` have the same dimension, `U M` is not zero for `M` not
zero, and `F X ⊗ F Y ≅ F (X ⊗ (U 𝟙 ⊗ Y))`.  Then `C` and `D` have the same Frobenius–Perron
dimension. -/
theorem FPdimCat_eq_of_free (F : C ⥤ D) [F.Additive] (U : D → C)
    (h1 : ∀ X Y : C, Nonempty (F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ (U (𝟙_ D) ⊗ Y))))
    (h2 : ∀ (X : C) (M : D), Module.finrank k (F.obj X ⟶ M) = Module.finrank k (X ⟶ U M))
    (h4 : ∀ M : D, ¬ IsZero M → ¬ IsZero (U M)) :
    FPdimCat k D = FPdimCat k C := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hsC := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hsD := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  let rigD := IsMultitensor.rigidCategory k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  -- the dimensions of `U M` and of `F X` through the multiplicities `dim Hom(F x, m)`
  have hu : ∀ M : D, FPdim (U M) =
      ∑ x : SimpleClass C, (finrank k (F.obj x.out ⟶ M) : ℝ) * FPdim x.out := fun M => by
    rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun x _ => by rw [h2]
  have hf : ∀ X : C, FPdim (F.obj X) =
      ∑ m : SimpleClass D, (finrank k (F.obj X ⟶ m.out) : ℝ) * FPdim m.out := fun X => by
    rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun m _ => by rw [finrank_hom_symm_of_split k hsD]
  have hmult : ∀ (Z : C) (M : D), finrank k (F.obj Z ⟶ M) =
      ∑ y : SimpleClass C, finrank k (y.out ⟶ Z) * finrank k (F.obj y.out ⟶ M) := fun Z M => by
    rw [h2, finrank_hom_eq_sum_simpleClass k hsC]
    exact Finset.sum_congr rfl fun y _ => by rw [h2, finrank_hom_symm_of_split k hsC]
  have hfadd : ∀ Z : C, FPdim (F.obj Z) =
      ∑ y : SimpleClass C, (finrank k (y.out ⟶ Z) : ℝ) * FPdim (F.obj y.out) := fun Z => by
    rw [hf Z]
    have h : ∀ m : SimpleClass D, (finrank k (F.obj Z ⟶ m.out) : ℝ) * FPdim m.out =
        ∑ y : SimpleClass C, (finrank k (y.out ⟶ Z) : ℝ) *
          ((finrank k (F.obj y.out ⟶ m.out) : ℝ) * FPdim m.out) := fun m => by
      rw [hmult Z m.out]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [hf y.out, Finset.mul_sum]
  -- positivity
  have hunit : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hA0 : ¬ IsZero (U (𝟙_ D)) := h4 _ (Simple.not_isZero _)
  have hapos : 0 < FPdim (U (𝟙_ D)) :=
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k _ hA0)
  have hdC : ∀ x : SimpleClass C, 0 < FPdim x.out := fun x =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _))
  have hdD : ∀ m : SimpleClass D, 0 < FPdim m.out := fun m =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k m.out (Simple.not_isZero _))
  have hS1 : 0 < ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj w.out) := by
    obtain ⟨x, hx⟩ := exists_finrank_out_ne_zero k hA0
    have hFx : ¬ IsZero (F.obj x.out) := fun h0 => by
      apply hx
      rw [← h2]
      have : Subsingleton (F.obj x.out ⟶ 𝟙_ D) := ⟨fun f g => h0.eq_of_src f g⟩
      exact finrank_zero_of_subsingleton
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hdC w).le (FrobeniusPerron.FPdim_nonneg _))
      ⟨x, Finset.mem_univ _, mul_pos (hdC x)
        (lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k _ hFx))⟩
  -- (i) the dimension of `F X`
  have hi : ∀ X : C, FPdim (F.obj X) = FPdim (U (𝟙_ D)) * FPdim X := fun X => by
    have key : FPdim (F.obj X) * ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj w.out) =
        (FPdim (U (𝟙_ D)) * FPdim X) *
          ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj w.out) := by
      calc FPdim (F.obj X) * ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj w.out)
          = ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj (X ⊗ (U (𝟙_ D) ⊗ w.out))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            obtain ⟨e⟩ := h1 X w.out
            rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_tensor k]
            ring
        _ = ∑ w : SimpleClass C, ∑ y : SimpleClass C, FPdim w.out *
              ((finrank k (y.out ⟶ X ⊗ (U (𝟙_ D) ⊗ w.out)) : ℝ) * FPdim (F.obj y.out)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hfadd, Finset.mul_sum]
        _ = ∑ y : SimpleClass C, (∑ w : SimpleClass C,
              (finrank k (y.out ⟶ (X ⊗ U (𝟙_ D)) ⊗ w.out) : ℝ) * FPdim w.out) *
                FPdim (F.obj y.out) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [(Linear.homCongr k (Iso.refl y.out) (α_ X (U (𝟙_ D)) w.out).symm).finrank_eq]
            ring
        _ = ∑ y : SimpleClass C, (FPdim (X ⊗ U (𝟙_ D)) * FPdim y.out) *
              FPdim (F.obj y.out) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [sum_finrank_hom_tensor_out_mul_FPdim k y.out (X ⊗ U (𝟙_ D))]
        _ = (FPdim (U (𝟙_ D)) * FPdim X) *
              ∑ w : SimpleClass C, FPdim w.out * FPdim (F.obj w.out) := by
            rw [FrobeniusPerron.FPdim_tensor k, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
    exact mul_right_cancel₀ hS1.ne' key
  -- (ii) the dimension of `U m`: a positive matrix with two positive eigenvectors
  obtain ⟨T, hTdef⟩ : ∃ T : SimpleClass D → SimpleClass D → ℝ, ∀ m₀ m, T m₀ m =
      ∑ x : SimpleClass C, FPdim x.out * (finrank k (m₀.out ⟶ F.obj x.out ⊗ m.out) : ℝ) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = FPdim (U (𝟙_ D)) * ∑ x : SimpleClass C, FPdim x.out ^ 2 :=
    ⟨_, rfl⟩
  have hT : ∀ m₀ m, 0 < T m₀ m := fun m₀ m => by
    have hW : ¬ IsZero (m₀.out ⊗ (m.outᘁ : D)) := fun h0 => by
      have h5 := FrobeniusPerron.FPdim_of_isZero h0
      have h6 : FPdim (m.outᘁ : D) = FPdim m.out :=
        GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k m.out (m.outᘁ)
      rw [FrobeniusPerron.FPdim_tensor k, h6] at h5
      exact (mul_pos (hdD m₀) (hdD m)).ne' h5
    obtain ⟨x, hx⟩ := exists_finrank_out_ne_zero k (h4 _ hW)
    have hx' : finrank k (m₀.out ⟶ F.obj x.out ⊗ m.out) ≠ 0 := by
      rw [finrank_hom_symm_of_split k hsD,
        (tensorRightHomLinearEquiv (k := k) (F.obj x.out) m.out (m.outᘁ) m₀.out).finrank_eq, h2]
      exact hx
    rw [hTdef]
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hdC y).le (Nat.cast_nonneg _))
      ⟨x, Finset.mem_univ _, mul_pos (hdC x) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hx'))⟩
  have hB : ∀ m₀ : SimpleClass D,
      ∑ m : SimpleClass D, T m₀ m * FPdim m.out = S * FPdim m₀.out := fun m₀ => by
    calc ∑ m : SimpleClass D, T m₀ m * FPdim m.out
        = ∑ x : SimpleClass C, FPdim x.out * ∑ m : SimpleClass D,
            (finrank k (m₀.out ⟶ F.obj x.out ⊗ m.out) : ℝ) * FPdim m.out := by
          rw [Finset.sum_congr rfl fun m _ => by rw [hTdef, Finset.sum_mul], Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ x : SimpleClass C, FPdim x.out * (FPdim (F.obj x.out) * FPdim m₀.out) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_finrank_hom_tensor_out_mul_FPdim k m₀.out (F.obj x.out)]
      _ = S * FPdim m₀.out := by
          rw [hSdef, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [hi]; ring
  have hA : ∀ m₀ : SimpleClass D,
      ∑ m : SimpleClass D, T m₀ m * FPdim (U m.out) = S * FPdim (U m₀.out) := fun m₀ => by
    have hin : ∀ x x' : SimpleClass C, ∑ m : SimpleClass D,
        (finrank k (m₀.out ⟶ F.obj x.out ⊗ m.out) : ℝ) *
          (finrank k (F.obj x'.out ⟶ m.out) : ℝ) =
        (finrank k (U m₀.out ⟶ (x.out ⊗ U (𝟙_ D)) ⊗ x'.out) : ℝ) := fun x x' => by
      obtain ⟨e⟩ := h1 x.out x'.out
      have h5 : finrank k (m₀.out ⟶ F.obj x.out ⊗ F.obj x'.out) =
          finrank k (U m₀.out ⟶ (x.out ⊗ U (𝟙_ D)) ⊗ x'.out) := by
        rw [(Linear.homCongr k (Iso.refl m₀.out) e).finrank_eq,
          finrank_hom_symm_of_split k hsD, h2, finrank_hom_symm_of_split k hsC,
          (Linear.homCongr k (Iso.refl (U m₀.out))
            (α_ x.out (U (𝟙_ D)) x'.out).symm).finrank_eq]
      rw [← h5, finrank_hom_tensor_eq_sum_out k m₀.out (F.obj x.out) (F.obj x'.out)]
      push_cast
      exact Finset.sum_congr rfl fun m _ => by
        rw [finrank_hom_symm_of_split k hsD m.out]
        ring
    calc ∑ m : SimpleClass D, T m₀ m * FPdim (U m.out)
        = ∑ x : SimpleClass C, FPdim x.out * ∑ x' : SimpleClass C,
            (∑ m : SimpleClass D, (finrank k (m₀.out ⟶ F.obj x.out ⊗ m.out) : ℝ) *
              (finrank k (F.obj x'.out ⟶ m.out) : ℝ)) * FPdim x'.out := by
          rw [Finset.sum_congr rfl fun m _ => by rw [hTdef, hu, Finset.sum_mul_sum],
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ x : SimpleClass C, FPdim x.out *
            (FPdim (x.out ⊗ U (𝟙_ D)) * FPdim (U m₀.out)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_congr rfl fun x' _ => by rw [hin x x'],
            sum_finrank_hom_tensor_out_mul_FPdim k (U m₀.out) (x.out ⊗ U (𝟙_ D))]
      _ = S * FPdim (U m₀.out) := by
          rw [hSdef, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by
            rw [FrobeniusPerron.FPdim_tensor k]
            ring
  have hne : Nonempty (SimpleClass D) := ⟨SimpleClass.unit k D⟩
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_pos_of_eigen T hT S (fun m => FPdim (U m.out))
    (fun m => FPdim m.out) (fun m => FrobeniusPerron.FPdim_nonneg _) hdD hA hB
  have hcA : c = FPdim (U (𝟙_ D)) := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
    have h6 := hc (SimpleClass.unit k D)
    simp only [FrobeniusPerron.FPdim_unit_out k, mul_one] at h6
    rw [← h6, hu, hu]
    exact Finset.sum_congr rfl fun x _ => by
      rw [(Linear.homCongr k (Iso.refl (F.obj x.out)) e).finrank_eq]
  subst hcA
  -- (iii) the double count
  have hfin : FPdim (U (𝟙_ D)) * FPdimCat k D = FPdim (U (𝟙_ D)) * FPdimCat k C := by
    rw [FPdimCat, FPdimCat, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    calc FPdim (U (𝟙_ D)) * ∑ m : SimpleClass D, FPdim m.out ^ 2
        = ∑ m : SimpleClass D, FPdim m.out * FPdim (U m.out) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by
            rw [hc m]
            ring
      _ = ∑ x : SimpleClass C, FPdim x.out * FPdim (F.obj x.out) := by
          have h7 : ∀ m : SimpleClass D, FPdim m.out * FPdim (U m.out) =
              ∑ x : SimpleClass C, FPdim x.out *
                ((finrank k (F.obj x.out ⟶ m.out) : ℝ) * FPdim m.out) := fun m => by
            rw [hu, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [Finset.sum_congr rfl fun m _ => h7 m, Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by rw [hf x.out, Finset.mul_sum]
      _ = FPdim (U (𝟙_ D)) * ∑ x : SimpleClass C, FPdim x.out ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by
            rw [hi]
            ring
  exact mul_left_cancel₀ hapos.ne' hfin

end Free

end TensorCat
