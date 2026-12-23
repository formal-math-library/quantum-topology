import Canon.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.BraidingTranspose

/-!
# The multiplication of the coend of `X ⊗ X∨`: the two squares

The two families of equations that describe the multiplication of the coend `∫ X ⊗ X∨` are
equivalent, because the two braids differ by the braiding `c_{L,M}` on the first factor and
its transpose on the second (`TensorCat.dualCoendBraidML_comp`), which a dinatural family
does not see (`TensorCat.IsDinaturalDual.map_dualCoendBraidLM_comp`). Hence either family
alone characterises the multiplication (`TensorCat.isDualCoendMul_iff_LM`,
`TensorCat.isDualCoendMul_iff_ML`). The multiplication is unique when the morphisms
`i_L ⊗ i_M` are jointly epimorphic (`TensorCat.IsDualCoendMul.eq_of_LM`,
`TensorCat.IsDualCoendMul.eq_of_ML`), which holds when tensoring on either side is a left
adjoint (`TensorCat.IsDualCoend.tensorHom_jointly_epi`).
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D]

/-- The braid of (1.2.3), followed by `c_{L,M}⁻¹` on the first factor and by the transpose of
`c_{L,M}` on the second, is the braid of (1.2.2). -/
theorem dualCoendBraidML_comp (L M : C) :
    dualCoendBraidML L M ≫ (β_ L M).inv ▷ (ᘁ(M ⊗ L)) ≫
      (L ⊗ M) ◁ leftAdjointMate (β_ L M).hom = dualCoendBraidLM L M :=
  coendBraid_comp_braiding_inv_comp_leftAdjointMate L M

/-- A dinatural family does not distinguish the braids of (1.2.2) and (1.2.3):
`g_{L ⊗ M} ∘ (L ⊗ c_{L∨, M ⊗ M∨}) = g_{M ⊗ L} ∘ (c_{L ⊗ L∨, M} ⊗ M∨)`. -/
theorem IsDinaturalDual.map_dualCoendBraidLM_comp {ι : C ⥤ D} {Z : D}
    {g : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z} (hg : IsDinaturalDual ι g) (L M : C) :
    ι.map (dualCoendBraidLM L M) ≫ g (L ⊗ M) = ι.map (dualCoendBraidML L M) ≫ g (M ⊗ L) := by
  rw [← dualCoendBraidML_comp, ← Category.assoc, ι.map_comp, Category.assoc,
    ← hg (β_ L M).hom, ← ι.map_comp_assoc, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id]

variable [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {hF : IsDualCoend ι F i}

/-- The equations (1.2.2) alone characterise the multiplication of the coend. -/
theorem isDualCoendMul_iff_LM (m : F ⊗ F ⟶ F) :
    IsDualCoendMul ι hF m ↔ ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M) :=
  ⟨fun h L M => (h L M).1, fun h L M =>
    ⟨h L M, by rw [h L M, hF.1.map_dualCoendBraidLM_comp]⟩⟩

/-- The equations (1.2.3) alone characterise the multiplication of the coend. -/
theorem isDualCoendMul_iff_ML (m : F ⊗ F ⟶ F) :
    IsDualCoendMul ι hF m ↔ ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L) :=
  ⟨fun h L M => (h L M).2, fun h L M =>
    ⟨by rw [h L M, hF.1.map_dualCoendBraidLM_comp], h L M⟩⟩

omit [BraidedCategory C] [ι.Monoidal] in
/-- If tensoring with an object of `Ĉ` on either side is a left adjoint, the morphisms
`i_L ⊗ i_M` of a coend are jointly epimorphic. -/
theorem IsDualCoend.tensorHom_jointly_epi (hF : IsDualCoend ι F i)
    [∀ X : D, (tensorLeft X).IsLeftAdjoint] [∀ X : D, (tensorRight X).IsLeftAdjoint] ⦃Z : D⦄
    (a b : F ⊗ F ⟶ Z) (h : ∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) : a = b := by
  let adjR := Adjunction.ofIsLeftAdjoint (tensorRight F)
  refine (adjR.homEquiv _ _).injective (hF.hom_ext fun L => ?_)
  rw [← adjR.homEquiv_naturality_left, ← adjR.homEquiv_naturality_left]
  congr 1
  let adjL := Adjunction.ofIsLeftAdjoint (tensorLeft (ι.obj (L ⊗ (ᘁL : C))))
  refine (adjL.homEquiv _ _).injective (hF.hom_ext fun M => ?_)
  rw [← adjL.homEquiv_naturality_left, ← adjL.homEquiv_naturality_left]
  congr 1
  simpa [tensorHom_def'] using h L M

/-- A morphism that satisfies the equations (1.2.2) is the multiplication of the coend, when
the morphisms `i_L ⊗ i_M` are jointly epimorphic. -/
theorem IsDualCoendMul.eq_of_LM (hFF : ∀ ⦃Z : D⦄ (a b : F ⊗ F ⟶ Z),
      (∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) → a = b)
    {m m' : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m)
    (hm' : ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m' = μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M)) : m' = m :=
  hFF m' m fun L M => (hm' L M).trans (hm L M).1.symm

/-- A morphism that satisfies the equations (1.2.3) is the multiplication of the coend, when
the morphisms `i_L ⊗ i_M` are jointly epimorphic. -/
theorem IsDualCoendMul.eq_of_ML (hFF : ∀ ⦃Z : D⦄ (a b : F ⊗ F ⟶ Z),
      (∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) → a = b)
    {m m' : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m)
    (hm' : ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m' = μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L)) : m' = m :=
  hFF m' m fun L M => (hm' L M).trans (hm L M).2.symm

end TensorCat
