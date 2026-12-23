import Canon.Lemmas.TensorCat.FPGauss.Deligne

/-!
# The Frobenius–Perron dimension of a Deligne product

* `TensorCat.IsDeligneProduct.FPdimCat_eq_mul`: the Frobenius–Perron dimension of a Deligne
  product of fusion categories is the product of their dimensions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace TensorCat

/-- The Frobenius–Perron dimension of a Deligne product of fusion categories is the product of
the dimensions of the factors: its simple objects are the products `T (X, Y)` of simple objects,
of dimension `FPdim X * FPdim Y`. -/
theorem IsDeligneProduct.FPdimCat_eq_mul {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k C] [IsFusion k D] [IsFusion k E]
    {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T) :
    FPdimCat k E = FPdimCat k C * FPdimCat k D := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have hsimple : ∀ p, Simple (S p) := fun p =>
    simple_of_forall_decomposition o hs hdec p (hne p)
  let φ : SimpleClass C × SimpleClass D → SimpleClass E := fun p =>
    haveI := hsimple p
    SimpleClass.mk (S p)
  have hφ : ∀ p, Nonempty ((φ p).out ≅ S p) := fun p =>
    haveI := hsimple p
    SimpleClass.nonempty_out_mk_iso (S p)
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · by_contra hpq
      exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false
        ((hφ p).some.symm ≪≫ eqToIso (congrArg (fun z : SimpleClass E => z.out) h) ≪≫
          (hφ q).some)
    · obtain ⟨DZ⟩ := hdec z.out
      obtain ⟨p, ⟨e⟩⟩ := exists_iso_of_simple DZ
      exact ⟨p, SimpleClass.eq_of_nonempty_out_iso ⟨(hφ p).some ≪≫ e⟩⟩
  rw [FPdimCat, FPdimCat, FPdimCat, ← finsum_comp_equiv (Equiv.ofBijective φ hbij),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.ofBijective_apply, FrobeniusPerron.FPdim_eq_of_iso (hφ (a, b)).some,
    hT.FPdim_map_prod a.out b.out, mul_pow]

end TensorCat
