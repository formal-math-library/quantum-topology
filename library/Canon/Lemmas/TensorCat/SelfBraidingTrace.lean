import Canon.Lemmas.CategoryTheory.PostcompTrace
import Canon.TensorCat.ProdBraided

/-!
# The trace of the braiding of an object with itself

For objects `s` and `U` of a braided category that is linear over a field `k`, the braiding
`c_{U,U}` acts on the space of morphisms `s ⟶ U ⊗ U` by post-composition.  Its trace
`TensorCat.selfBraidingTrace k s U` only depends on the isomorphism classes of `s` and `U`, is
preserved by full and faithful braided linear functors, and is multiplicative for Deligne
products whose product functor is braided.  For an invertible object `U` with `U ⊗ U ≅ s` it is
the scalar by which `c_{U,U}` acts; for the non-invertible simple object `σ` of an Ising
category, the traces for `s = 𝟙` and `s = ψ` are the two eigenvalues of `c_{σ,σ}`.
-/

universe w v u u'

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]

section Basic

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- The trace of the braiding `c_{U,U}` on the morphisms `s ⟶ U ⊗ U`: the trace of the linear
map `x ↦ x ≫ c_{U,U}`. -/
noncomputable def selfBraidingTrace (s U : C) : k :=
  LinearMap.trace k (s ⟶ U ⊗ U) (Linear.rightComp k s (β_ U U).hom)

/-- The trace of the braiding of `U` with itself on `s ⟶ U ⊗ U` only depends on the
isomorphism classes of `s` and `U`. -/
theorem selfBraidingTrace_congr {s s' U U' : C} (a : s ≅ s') (c : U ≅ U') :
    selfBraidingTrace k s U = selfBraidingTrace k s' U' :=
  Linear.trace_rightComp_eq_of_iso a (c ⊗ᵢ c) _ _
    (BraidedCategory.braiding_naturality c.hom c.hom).symm

/-- A full and faithful braided linear functor preserves the trace of the braiding of an object
with itself. -/
theorem selfBraidingTrace_map (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (s U : C) :
    selfBraidingTrace k (F.obj s) (F.obj U) = selfBraidingTrace k s U := by
  unfold selfBraidingTrace
  rw [← Linear.trace_rightComp_map F s (β_ U U).hom]
  exact Linear.trace_rightComp_eq_of_iso (Iso.refl _) (Functor.Monoidal.μIso F U U) _ _
    (Functor.Braided.braided (F := F) U U).symm

omit [BraidedCategory C] [BraidedCategory D] in
/-- A full and faithful monoidal linear functor preserves the dimension of the space of
morphisms into a tensor product. -/
theorem finrank_hom_tensor_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (s U V : C) :
    Module.finrank k (F.obj s ⟶ F.obj U ⊗ F.obj V) = Module.finrank k (s ⟶ U ⊗ V) := by
  rw [(LinearEquiv.ofBijective (F.mapLinearMap k (X := s) (Y := U ⊗ V))
      ⟨F.map_injective, F.map_surjective⟩).finrank_eq]
  exact (Linear.homCongr k (Iso.refl (F.obj s)) (Functor.Monoidal.μIso F U V)).finrank_eq

end Basic

section Deligne

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type*} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

variable {k}

/-- For a Deligne product whose product functor `T` is braided, the trace of the braiding of
`T (U₁, U₂)` with itself on `T (s₁, s₂) ⟶ T (U₁, U₂) ⊗ T (U₁, U₂)` is the product of the traces
of the braidings of `U₁` and of `U₂` with themselves on `s₁ ⟶ U₁ ⊗ U₁` and on
`s₂ ⟶ U₂ ⊗ U₂`. -/
theorem IsDeligneProduct.selfBraidingTrace {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hT' : IsProdBraided T) (s₁ U₁ : C) (s₂ U₂ : D)
    [Module.Finite k (s₁ ⟶ U₁ ⊗ U₁)] [Module.Finite k (s₂ ⟶ U₂ ⊗ U₂)] :
    TensorCat.selfBraidingTrace k (T.obj (s₁, s₂)) (T.obj (U₁, U₂)) =
      TensorCat.selfBraidingTrace k s₁ U₁ * TensorCat.selfBraidingTrace k s₂ U₂ := by
  unfold TensorCat.selfBraidingTrace
  rw [← hT.trace_rightComp s₁ s₂ (β_ U₁ U₁).hom (β_ U₂ U₂).hom]
  exact Linear.trace_rightComp_eq_of_iso (Iso.refl _)
    (Functor.Monoidal.μIso T (U₁, U₂) (U₁, U₂)) _ _ (hT' U₁ U₁ U₂ U₂).symm

omit [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] in
/-- For a Deligne product with monoidal product functor `T`, the dimension of the space of
morphisms `T (s₁, s₂) ⟶ T (U₁, U₂) ⊗ T (V₁, V₂)` is the product of the dimensions of
`s₁ ⟶ U₁ ⊗ V₁` and of `s₂ ⟶ U₂ ⊗ V₂`. -/
theorem IsDeligneProduct.finrank_hom_tensor {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) (s₁ U₁ V₁ : C) (s₂ U₂ V₂ : D) :
    Module.finrank k (T.obj (s₁, s₂) ⟶ T.obj (U₁, U₂) ⊗ T.obj (V₁, V₂)) =
      Module.finrank k (s₁ ⟶ U₁ ⊗ V₁) * Module.finrank k (s₂ ⟶ U₂ ⊗ V₂) := by
  rw [← hT.finrank_hom_obj s₁ (U₁ ⊗ V₁) s₂ (U₂ ⊗ V₂)]
  exact (Linear.homCongr k (Iso.refl (T.obj (s₁, s₂)))
    (Functor.Monoidal.μIso T (U₁, U₂) (V₁, V₂))).finrank_eq

end Deligne

end TensorCat
