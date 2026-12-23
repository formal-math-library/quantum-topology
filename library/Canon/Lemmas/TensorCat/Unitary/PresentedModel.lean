/-
A unitary model that lies strictly over a category.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.Unitary.Presented

/-!
# A unitary model that lies strictly over a category

* `TensorCat.Presented.rightTrace_toBase_map`: traces of presented endomorphisms.
* `TensorCat.exists_unitaryModel_surjective`: a unitary modular category which is braided
  equivalent to `Q`, with the twist and the dimensions of `Q`, can be replaced by one whose
  equivalence with `Q` is surjective on objects and has identities as structure morphisms.
-/

universe v v' u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The trace of an endomorphism of a presented object, read in `Q`, is the trace of the image
of its model. -/
theorem Presented.rightTrace_toBase_map {U : Type u} [Category.{v} U] {Q : Type u}
    [Category.{v'} Q] [MonoidalCategory Q] [RightRigidCategory Q] [PivotalCategoryB Q]
    (F : U ⥤ Q) {p : Presented F} (g : p ⟶ p) :
    PivotalCategoryB.rightTrace ((Presented.toBase F).map g) =
      PivotalCategoryB.rightTrace (F.map g.hom) := by
  change PivotalCategoryB.rightTrace (p.2.2.inv ≫ F.map g.hom ≫ p.2.2.hom) = _
  rw [PivotalCategoryB.rightTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A unitary modular model of `Q` gives one that lies strictly over `Q`: its equivalence with
`Q` is surjective on objects and its structure morphisms are identities. -/
theorem exists_unitaryModel_surjective {U : Type u} [Category.{v} U] [Preadditive U] [Linear ℂ U]
    [MonoidalCategory U] [BraidedCategory U] [IsFusion ℂ U] [DaggerCategory U]
    [IsUnitaryModular U] {Q : Type u} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q] [PivotalCategoryB Q]
    (F : U ⥤ Q) [F.Braided]
    [F.IsEquivalence] [F.Additive] [F.Linear ℂ] {θ' : 𝟭 U ≅ 𝟭 U} {θ : 𝟭 Q ≅ 𝟭 Q}
    (h : ∀ A, F.map (θ'.hom.app A) = θ.hom.app (F.obj A))
    (hd : ∀ A, DaggerCategory.dagger (θ'.hom.app A) = θ'.inv.app A)
    (hdim : ∀ A : U, Simple A → ∃ (B : U) (P : ExactPairing A B) (d : ℝ), 0 < d ∧
      P.coevaluation' ≫ DaggerCategory.dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ U) ∧
      DaggerCategory.dagger P.evaluation' ≫ P.evaluation' = (d : ℂ) • 𝟙 (𝟙_ U) ∧
      ribbonDim θ (F.obj A) = (d : ℂ) • 𝟙 (𝟙_ Q))
    (htr : ∀ (A B : U) (f : A ⟶ B), f ≠ 0 → ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (F.map (f ≫ DaggerCategory.dagger f)) =
        (r : ℂ) • 𝟙 (𝟙_ Q)) :
    ∃ (W : Type (max u v')) (_ : Category.{v} W) (_ : Preadditive W) (_ : Linear ℂ W)
      (_ : MonoidalCategory W) (_ : BraidedCategory W) (_ : IsFusion ℂ W)
      (_ : DaggerCategory W) (G : W ⥤ Q) (_ : G.Braided),
      IsUnitaryModular W ∧ G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
      Function.Surjective G.obj ∧
      (∀ X Y : W, ∃ e : G.obj X ⊗ G.obj Y = G.obj (X ⊗ Y),
        Functor.LaxMonoidal.μ G X Y = eqToHom e) ∧
      (∃ e : 𝟙_ Q = G.obj (𝟙_ W), Functor.LaxMonoidal.ε G = eqToHom e) ∧
      (∀ (X Y : W) (f : X ⟶ Y), f ≠ 0 → ∃ r : ℝ, 0 < r ∧
        PivotalCategoryB.rightTrace (G.map (f ≫ DaggerCategory.dagger f)) =
          (r : ℂ) • 𝟙 (𝟙_ Q)) ∧
      (∀ X : W, ∃ t : X ≅ X,
        G.map t.hom = θ.hom.app (G.obj X) ∧ DaggerCategory.dagger t.hom = t.inv) ∧
      ∀ X : W, Simple X → ∃ (Y : W) (P : ExactPairing X Y) (d : ℝ), 0 < d ∧
        P.coevaluation' ≫ DaggerCategory.dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ W) ∧
        DaggerCategory.dagger P.evaluation' ≫ P.evaluation' = (d : ℂ) • 𝟙 (𝟙_ W) ∧
        ribbonDim θ (G.obj X) = (d : ℂ) • 𝟙 (𝟙_ Q) := by
  refine ⟨Presented.{v, v', u, u} F, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Presented.toBase F, inferInstance,
    Presented.isUnitaryModular F, inferInstance, inferInstance, inferInstance,
    Presented.toBase_obj_surjective F, Presented.exists_toBase_μ_eq F,
    Presented.exists_toBase_ε_eq F, fun p p' f hf => ?_, Presented.exists_iso_toBase_map_eq F h hd,
    fun p hp => ?_⟩
  · obtain ⟨r, hr, er⟩ := htr p.1 p'.1 f.hom fun e => hf (InducedCategory.hom_ext e)
    refine ⟨r, hr, (Presented.rightTrace_toBase_map F _).trans ?_⟩
    rw [← er, ← Presented.dagger_hom F f]
    rfl
  obtain ⟨B, P, d, hd', h1, h2, h3⟩ := hdim p.1 (simple_obj (Presented.toModel F) p)
  obtain ⟨p', P', h1', h2'⟩ := Presented.exists_exactPairing F p P h1 h2
  exact ⟨p', P', d, hd', h1', h2', (ribbonDim_eq_of_iso θ p.2.2).symm.trans h3⟩

end TensorCat
