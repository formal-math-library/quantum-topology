/-
The Frobenius–Perron Gauss sum of a Deligne product is the product of the Frobenius–Perron
Gauss sums.
-/
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.FPGauss.Basic
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# The Frobenius–Perron Gauss sum of a Deligne product

Let `C` and `D` be braided fusion categories over the complex numbers and let a monoidal
functor `T : C × D ⥤ E`, braided for the product braiding (`TensorCat.IsProdBraided`), exhibit
a braided category `E` with duals as their Deligne product (`TensorCat.IsDeligneProduct`).

* `TensorCat.kinkTrace_map_prod`: the closed kink of `T (f, g)`, for the dual `T (X', Y')` of
  `T (X, Y)`, is the image under `T` of the pair of the closed kinks of `f` and `g`, between
  the unit comparisons of `T`.
* `TensorCat.IsDeligneProduct.FPdim_map_prod`: the Frobenius–Perron dimension of `T (X, Y)` is
  the product of those of `X` and `Y`.
* `TensorCat.fpGaussSum_eq_mul_of_isDeligneProduct`: the Frobenius–Perron Gauss sum of `E` is
  the product of those of `C` and `D`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace TensorCat

section Kink

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- Let `T : C × D ⥤ E` be a monoidal functor that is braided for the direct product braiding.
The closed kink of `T (f, g)`, for the image under `T` of the componentwise pairing of `(X, Y)`
and `(X', Y')`, is the image under `T` of the pair of the closed kinks of `f` and `g`, between
the unit comparisons of `T`. -/
theorem kinkTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T) (X X' : C)
    (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ X) (g : Y ⟶ Y) :
    @kinkTrace E _ _ _ (T.obj (X, Y)) (T.obj (X', Y'))
        (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (X, Y) (X', Y')
          (prodExactPairing X X' Y Y'))
        (T.map (Prod.mkHom f g)) =
      ε T ≫ T.map (Prod.mkHom (kinkTrace X X' f) (kinkTrace Y Y' g)) ≫ η T := by
  let _ : ExactPairing (C := C × D) (X, Y) (X', Y') := prodExactPairing X X' Y Y'
  let _ : ExactPairing (T.obj (X, Y)) (T.obj (X', Y')) :=
    Functor.Monoidal.mapExactPairing T (X, Y) (X', Y')
  unfold kinkTrace
  change (ε T ≫ T.map (Prod.mkHom (η_ X X') (η_ Y Y')) ≫ δ T (X, Y) (X', Y')) ≫
      T.map (Prod.mkHom f g) ▷ T.obj (X', Y') ≫
      (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫
      (μ T (X', Y') (X, Y) ≫ T.map (Prod.mkHom (ε_ X X') (ε_ Y Y')) ≫ η T) = _
  have hb := hT X X' Y Y'
  simp only [Category.assoc]
  rw [δ_natural_left_assoc, ← reassoc_of% hb, Functor.Monoidal.δ_μ_assoc]
  simp only [← T.map_comp_assoc]
  rfl

end Kink

section FPdim

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- **Frobenius–Perron dimensions in a Deligne product.** For a monoidal functor `T` exhibiting
a fusion category as the Deligne product of two fusion categories, the Frobenius–Perron
dimension of `T (X, Y)` is the product of those of `X` and `Y`. -/
theorem IsDeligneProduct.FPdim_map_prod [IsFusion k C] [IsFusion k D] [IsFusion k E]
    (hT : IsDeligneProduct k T) (X : C) (Y : D) :
    FPdim (T.obj (X, Y)) = FPdim X * FPdim Y := by
  let _ := IsLocallyFinite.toAbelian k E
  have := hT.additive_fstFunctor
  have := hT.additive_sndFunctor
  have := preservesFiniteLimits_of_isSemisimple k (fstFunctor T)
  have := preservesFiniteColimits_of_isSemisimple k (fstFunctor T)
  have := preservesFiniteLimits_of_isSemisimple k (sndFunctor T)
  have := preservesFiniteColimits_of_isSemisimple k (sndFunctor T)
  have e : T.obj (X, 𝟙_ D) ⊗ T.obj (𝟙_ C, Y) ≅ T.obj (X, Y) :=
    Functor.Monoidal.μIso T (X, 𝟙_ D) (𝟙_ C, Y) ≪≫ T.mapIso (Iso.prod (ρ_ X) (λ_ Y))
  rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_tensor k,
    ← FrobeniusPerron.FPdim_map_obj k k (fstFunctor T) X,
    ← FrobeniusPerron.FPdim_map_obj k k (sndFunctor T) Y]
  rfl

end FPdim

section GaussSum

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- **The Frobenius–Perron Gauss sum of a Deligne product.** Let `C` and `D` be braided fusion
categories over `ℂ`, and let a monoidal functor `T : C × D ⥤ E`, braided for the product
braiding, exhibit `E` as the Deligne product of `C` and `D`. Then the Frobenius–Perron Gauss
sum of `E` is the product of those of `C` and `D`: the simple objects of `E` are the images
`T (X, Y)` of the pairs of simple objects, and the closed kink and the Frobenius–Perron
dimension of `T (X, Y)` are the products of those of `X` and `Y`. -/
theorem fpGaussSum_eq_mul_of_isDeligneProduct [IsFusion ℂ C] [IsFusion ℂ D]
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) :
    fpGaussSum E = fpGaussSum C * fpGaussSum D := by
  classical
  have := hT.isFusion
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian ℂ D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  have := IsLocallyFinite.hasKernels ℂ C
  have := IsLocallyFinite.hasKernels ℂ D
  have hunitC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have hunitD : Function.Bijective (algebraMap ℂ (End (𝟙_ D))) := IsTensor.unit_end
  have hunitE : Function.Bijective (algebraMap ℂ (End (𝟙_ E))) := IsTensor.unit_end
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : ℂ, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : ℂ, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a.out inferInstance f
  -- the simple objects of the product
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : ℂ, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out ℂ)
      (nonempty_decomposition_out ℂ)
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have hsimple : ∀ p, Simple (S p) := fun p => simple_of_forall_decomposition o hs hdec p (hne p)
  have hinj : ∀ p q, Nonempty (S p ≅ S q) → p = q := by
    rintro p q ⟨e⟩
    by_contra hpq
    exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false e
  have hsurj : ∀ Z : E, Simple Z → ∃ p, Nonempty (Z ≅ S p) := by
    intro Z hZ
    obtain ⟨DZ⟩ := hdec Z
    obtain ⟨p, ⟨e⟩⟩ := exists_iso_of_simple DZ
    exact ⟨p, ⟨e.symm⟩⟩
  -- their duals and closed kinks
  let S' : SimpleClass C × SimpleClass D → E := fun p =>
    T.obj ((p.1.outᘁ : C), (p.2.outᘁ : D))
  let pE : ∀ p, ExactPairing (S p) (S' p) := fun p =>
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (p.1.out, p.2.out)
      ((p.1.outᘁ : C), (p.2.outᘁ : D))
      (prodExactPairing p.1.out (p.1.outᘁ : C) p.2.out (p.2.outᘁ : D))
  have hkink : ∀ p, kinkTrace (S p) (S' p) (𝟙 (S p)) =
      (endScalar ℂ (kinkTrace p.1.out (p.1.outᘁ : C) (𝟙 p.1.out)) *
        endScalar ℂ (kinkTrace p.2.out (p.2.outᘁ : D) (𝟙 p.2.out))) • 𝟙 (𝟙_ E) := by
    intro p
    have h2 := kinkTrace_map_prod T hb p.1.out (p.1.outᘁ : C) p.2.out (p.2.outᘁ : D)
      (𝟙 p.1.out) (𝟙 p.2.out)
    rw [show T.map (Prod.mkHom (𝟙 p.1.out) (𝟙 p.2.out)) = 𝟙 (T.obj (p.1.out, p.2.out)) from
      T.map_id (p.1.out, p.2.out)] at h2
    refine h2.trans ?_
    rw [← endScalar_smul_id_eq hunitC (kinkTrace p.1.out _ (𝟙 p.1.out)),
      ← endScalar_smul_id_eq hunitD (kinkTrace p.2.out _ (𝟙 p.2.out)),
      hT.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul,
      endScalar_smul_id_eq hunitC, endScalar_smul_id_eq hunitD]
    exact congrArg _ ((congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans
      (Functor.Monoidal.ε_η T))
  rw [fpGaussSum_eq_sum_of_complete S S' hinj hsurj, Fintype.sum_prod_type]
  unfold fpGaussSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hkink (a, b), endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap hunitE),
    hT.FPdim_map_prod a.out b.out, Complex.ofReal_mul]
  ring

end GaussSum

end TensorCat
