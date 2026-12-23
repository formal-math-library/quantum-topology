/-
The category of modules over a twisted group algebra in Vec_G^ω is semisimple.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.ModBiproducts
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraModule

/-!
# Semisimplicity of the modules over a twisted group algebra

For a twisted group algebra `A` of a subgroup in `Vec_G^ω`, over a field, every left module is
a finite direct sum of free modules on one-dimensional objects, and nonzero maps between these
are isomorphisms. So the category of modules is semisimple, locally finite, and finite when
`G` is finite.

* `TensorCat.RightAction.IsTwistedGroupAlgebra.exists_decomposition`: the decomposition.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.isSemisimple`,
  `TensorCat.RightAction.IsTwistedGroupAlgebra.isLocallyFinite`,
  `TensorCat.RightAction.IsTwistedGroupAlgebra.isFiniteAbelian`: the conclusions.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

namespace TensorCat

namespace RightAction

open VecG FreeLeftModule

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The underlying morphism, as a linear map. -/
def homLinear {A : VecG k ω} [MonObj A] (M N : CategoryTheory.Mod (VecG k ω) A) :
    (M ⟶ N) →ₗ[k] (M.X ⟶ N.X) where
  toFun f := f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Taking underlying morphisms is injective. -/
theorem homLinear_injective {A : VecG k ω} [MonObj A] (M N : CategoryTheory.Mod (VecG k ω) A) :
    Function.Injective (homLinear M N) :=
  fun f g h => CategoryTheory.Mod.hom_ext f g h

/-- The free modules on the lines of an object form a biproduct decomposition of the free
module on it. -/
def freeBicone {A : VecG k ω} [MonObj A] (V : VecG k ω) :
    Bicone (fun i : V.ι => free A (single k ω (V.deg i))) where
  pt := free A V
  π i := CategoryTheory.Mod.regular A ⊴ᵣ proj V i
  ι i := CategoryTheory.Mod.regular A ⊴ᵣ incl V i
  ι_π i j := by
    rw [← actionHomRight_comp]
    by_cases h : i = j
    · subst h
      rw [incl_proj, actionHomRight_id]
      simp
    · rw [incl_proj_of_ne V h, dif_neg h]
      refine CategoryTheory.Mod.hom_ext _ _ ?_
      change A ◁ (0 : single k ω (V.deg i) ⟶ single k ω (V.deg j)) = 0
      exact MonoidalPreadditive.whiskerLeft_zero

/-- The decomposition of a free module by lines is a biproduct. -/
theorem nonempty_freeBicone_isBilimit {A : VecG k ω} [MonObj A] (V : VecG k ω) :
    Nonempty (freeBicone (A := A) V).IsBilimit := by
  refine ⟨isBilimitOfTotal _ (homLinear_injective _ _ ?_)⟩
  rw [map_sum]
  change ∑ i : V.ι, A ◁ proj V i ≫ A ◁ incl V i = 𝟙 (A ⊗ V)
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [← whiskerLeft_sum, proj_incl_total, MonoidalCategory.whiskerLeft_id]

namespace IsTwistedGroupAlgebra

variable {A : VecG k ω} [MonObj A] {L : Subgroup G} {ψ : L → L → kˣ} {e : L ≃ A.ι}

/-- Every module is free on the span of its basis vectors of representative degree. -/
theorem nonempty_iso_free_core (hA : IsTwistedGroupAlgebra A L ψ e)
    (M : CategoryTheory.Mod (VecG k ω) A) : Nonempty (M ≅ free A (core L M.X)) := by
  let f : free A (core L M.X) ⟶ M := lift (coreIncl L M.X)
  have hf : IsIso f.hom := by
    change IsIso (A ◁ coreIncl L M.X ≫ act A M.X)
    rw [← id_tensorHom]
    exact isIso_coreMap hA
  have : IsIso f :=
    ⟨⟨CategoryTheory.Mod.Hom.mk' (inv f.hom) (by
        rw [IsIso.comp_inv_eq, Category.assoc, IsModHom.smul_hom, ← Category.assoc]
        change _ = (A ◁ inv f.hom ≫ A ◁ f.hom) ≫ _
        rw [← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]),
      CategoryTheory.Mod.hom_ext _ _ (IsIso.hom_inv_id f.hom),
      CategoryTheory.Mod.hom_ext _ _ (IsIso.inv_hom_id f.hom)⟩⟩
  exact ⟨(asIso f).symm⟩

/-- Every module is a finite direct sum of free modules on lines. -/
theorem exists_decomposition (hA : IsTwistedGroupAlgebra A L ψ e)
    (M : CategoryTheory.Mod (VecG k ω) A) :
    ∃ (n : ℕ) (c : Fin n → G) (b : Bicone fun a => free A (single k ω (c a))),
      Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  obtain ⟨φ⟩ := hA.nonempty_iso_free_core M
  obtain ⟨hb⟩ := nonempty_freeBicone_isBilimit (A := A) (core L M.X)
  let q := (@Fintype.equivFin (core L M.X).ι (core L M.X).1.fintype).symm
  refine ⟨_, fun a => (core L M.X).deg (q a), (freeBicone (core L M.X)).whisker q,
    ⟨((freeBicone (core L M.X)).whiskerIsBilimitIff q).2 hb⟩, ⟨φ⟩⟩

/-- A morphism between free modules on lines is zero or an isomorphism. -/
theorem eq_zero_or_isIso (hA : IsTwistedGroupAlgebra A L ψ e) (g h : G)
    (f : free A (single k ω g) ⟶ free A (single k ω h)) : f = 0 ∨ IsIso f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · exact Or.inr (hA.isIso_of_ne_zero hf)

/-- The category of modules over a twisted group algebra is semisimple. -/
theorem isSemisimple (hA : IsTwistedGroupAlgebra A L ψ e) :
    IsSemisimple (CategoryTheory.Mod (VecG k ω) A) :=
  SemisimpleAbelian.isSemisimple_of_family (fun g => free A (single k ω g))
    hA.eq_zero_or_isIso hA.exists_decomposition

/-- The morphism spaces of modules are finite-dimensional. -/
theorem finite_hom (M N : CategoryTheory.Mod (VecG k ω) A) : Module.Finite k (M ⟶ N) :=
  haveI := VecG.finite_hom (k := k) M.X N.X
  FiniteDimensional.of_injective (homLinear M N) (homLinear_injective M N)

/-- The category of modules over a twisted group algebra is locally finite. -/
theorem isLocallyFinite (hA : IsTwistedGroupAlgebra A L ψ e) :
    IsLocallyFinite k (CategoryTheory.Mod (VecG k ω) A) :=
  haveI := CategoryTheory.Mod.hasFiniteBiproducts (C := VecG k ω) (A := A)
  SemisimpleAbelian.isLocallyFinite_of_family k (fun g => free A (single k ω g))
    hA.eq_zero_or_isIso (fun _ _ => finite_hom _ _) hA.exists_decomposition

/-- The category of modules over a twisted group algebra of a finite group is finite. -/
theorem isFiniteAbelian [Finite G] (hA : IsTwistedGroupAlgebra A L ψ e) :
    IsFiniteAbelian k (CategoryTheory.Mod (VecG k ω) A) := by
  have := CategoryTheory.Mod.hasFiniteBiproducts (C := VecG k ω) (A := A)
  obtain ⟨m, R, hR⟩ :=
    SemisimpleAbelian.exists_list_of_family (fun g : G => free A (single k ω g))
  refine SemisimpleAbelian.isFiniteAbelian_of_schur k
    (· ∈ Set.range fun g : G => free A (single k ω g))
    (SemisimpleAbelian.schur_range_of_family _ hA.eq_zero_or_isIso) ?_
    (SemisimpleAbelian.forall_bicone_range_of_family _ hA.exists_decomposition) R hR
  rintro X Y ⟨g, rfl⟩ ⟨h, rfl⟩
  exact finite_hom _ _

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
