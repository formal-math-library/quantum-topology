import Canon.Lemmas.StringNet.GappedBoundary.StandardSolution
import Canon.Lemmas.TensorCat.BoundaryDual.StandardSolution
import Canon.Lemmas.TensorCat.MoritaContext.Label

/-!
# The quantum dimension of a boundary label in the category `B` of Kitaev and Kong

Let `C` be a C*-fusion category and `M` an indecomposable C*-module category. The categories `C`,
`M`, `Mᵒᵖ` and the dual category `D` of `C`, with formal sums of their objects, form the category
`B` of the unitary module endofunctors of `C ⊕ M`, whose unit object is the sum of those of `C` and
`D`. The dimension of an object `m` of `M` for the spherical duality of `B` is `boundaryDim C m`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace StringNet

open TensorCat DaggerCategory TensorCat.MoritaContext

attribute [local instance] DirectSum.preadditive DirectSum.linear DirectSum.daggerCategory
  TensorCat.oppositeUnitaryModuleEndDagger MonoidalCategory.selfLeftAction
  isCStarModuleCategory_prod_self

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-- The quantum dimension of a boundary label depends on its isomorphism class alone. -/
theorem boundaryDim_congr [IsModuleCategory ℂ C M] {m n : M} (e : m ≅ n) :
    boundaryDim C m = boundaryDim C n :=
  congrArg Real.sqrt (finsum_congr fun i => by
    rw [(Linear.homCongr ℂ (asIso (i.out ⊴ₗ e.hom)) e).finrank_eq])

variable [DaggerCategory C] [IsCStarFusion C] [DaggerCategory M] [hM : IsCStarModuleCategory C M]

/-- **The quantum dimension of a boundary label, as the source defines it.** A number `d` is the
quantum dimension of an object `m` of `M` if and only if the object `(x, n) ↦ (0, x ⊙ m)` of the
category `B` of unitary `C`-module endofunctors of `C ⊕ M` has a spherical duality with loop `d`. -/
theorem eq_boundaryDim_iff_exists_exactPairing (hi : IsIndecomposableModuleCategory C M) (m : M)
    (d : ℝ) : d = boundaryDim C m ↔
      ∃ (X Y : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory) (_ : ExactPairing X Y),
        (∀ p : C × M, IsZero ((functor X).obj p).1 ∧
          Nonempty (((functor X).obj p).2 ≅ p.1 ⊙ₗ m)) ∧
        (∀ p : C × M, app (η_ X Y ≫ dagger (η_ X Y)) p = ((d : ℂ) • 𝟙 p.1, 0)) ∧
        ∀ f : X ⟶ X, ∃ t : ℂ, ∀ p : C × M,
          app (η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y)) p = (t • 𝟙 p.1, 0) ∧
          app (dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y) p = (0, t • 𝟙 p.2) := by
  have := IsMultitensor.toIsLocallyFinite (k := ℂ) (C := C)
  have := hM.finite_semisimple.1.toIsLocallyFinite
  let := IsLocallyFinite.toAbelian ℂ C
  let := IsLocallyFinite.toAbelian ℂ M
  obtain ⟨w, hw⟩ := Abelian.hasZeroObject (C := C)
  obtain ⟨z, hz⟩ := Abelian.hasZeroObject (C := M)
  constructor
  · rintro rfl
    obtain ⟨conj, _, rbar, r, d, h⟩ := TensorCat.exists_isStandardSolution hi m
    obtain ⟨Y, hY, h1, h2⟩ := exists_exactPairing h hw hz
    obtain rfl := eq_boundaryDim_of_isStandardSolution h
    exact ⟨label hw m, Y, hY, fun p => ⟨hw, ⟨Iso.refl _⟩⟩, h1, h2⟩
  · rintro ⟨X, Y, _, hX, hd, hs⟩
    have hwm : IsZero (w ⊙ₗ m) := by
      rw [IsZero.iff_id_eq_zero, ← id_actionHomLeft, hw.eq_zero_of_src (𝟙 w)]
      simpa using ActionLinear.smul_actionHomLeft (0 : ℂ) (0 : w ⟶ w) m
    obtain ⟨conj, _, rbar, r, h⟩ := exists_isStandardSolution_of_exactPairing hw hz
      (fun n => (IsZero.iff_id_eq_zero _).2 (Prod.ext ((hX (w, n)).1.eq_of_src _ _)
        ((hwm.of_iso (hX (w, n)).2.some).eq_of_src _ _))) (hX _).1 hd hs
    rw [eq_boundaryDim_of_isStandardSolution h,
      boundaryDim_congr ((hX (𝟙_ C, z)).2.some ≪≫ λₗ m)]

end StringNet
