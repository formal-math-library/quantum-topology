import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Extension of scalars and filtered colimits

Extension of scalars of algebras commutes with filtered colimits.
-/

universe u v

open CategoryTheory Limits TensorProduct

namespace StatementNotions.EtaleCohomology

variable (k A A' : Type u) [CommRing k] [CommRing A] [CommRing A'] [Algebra k A'] [Algebra A A']

/-- Extension of scalars from `A` to `A'`, as a functor to the algebras over a base ring of `A'`. -/
def baseChange : CommAlgCat.{u} A ⥤ CommAlgCat.{u} k where
  obj E := .of k (A' ⊗[A] E)
  map f := CommAlgCat.ofHom
    ((Algebra.TensorProduct.map (AlgHom.id A' A') f.hom).restrictScalars k)
  map_id E := by
    ext1
    exact congr_arg (AlgHom.restrictScalars k) Algebra.TensorProduct.map_id
  map_comp f g := by
    ext1
    exact congr_arg (AlgHom.restrictScalars k) (Algebra.TensorProduct.map_id_comp _ _)

instance : PreservesFilteredColimits (baseChange k A A') where
  preserves_filtered_colimits J _ _ := by
    have : PreservesColimitsOfShape J
        ((forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A)) ⋙
          forget (ModuleCat.{u} A)) :=
      inferInstanceAs (PreservesColimitsOfShape J (forget (CommAlgCat.{u} A)))
    have : ReflectsColimitsOfShape J (forget (ModuleCat.{u} A)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have h : PreservesColimitsOfShape J
        ((forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))) :=
      preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{u} A))
    have : PreservesColimitsOfShape J (baseChange k A A' ⋙ forget (CommAlgCat.{u} k)) :=
      inferInstanceAs (PreservesColimitsOfShape J
        ((forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A)) ⋙
          MonoidalCategory.tensorLeft (ModuleCat.of A A') ⋙ forget (ModuleCat.{u} A)))
    have : ReflectsColimitsOfShape J (forget (CommAlgCat.{u} k)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (CommAlgCat.{u} k))

variable {k A A'} (J : FlasqueComplex.{u, v} k)

/-- A torsion cocycle at a filtered colimit comes from a torsion cocycle at one of the algebras. -/
theorem FlasqueComplex.exists_torsion_cocycle_of_ind {P : ObjectProperty (CommAlgCat.{u} A)}
    {C : Type u} [CommRing C] [Algebra A C] (hC : ObjectProperty.ind.{u} P (.of A C)) {n N : ℕ}
    {x : J.obj n (A' ⊗[A] C)} (hNx : N • x = 0) (hx : J.d n _ x = 0) :
    ∃ (E : CommAlgCat.{u} A) (f : E →ₐ[A] C) (y : J.obj n (A' ⊗[A] E)), P E ∧ N • y = 0 ∧
      J.d n _ y = 0 ∧
        J.map n ((Algebra.TensorProduct.map (AlgHom.id A' A') f).restrictScalars k) y = x := by
  obtain ⟨I, _, _, D, hD⟩ := hC
  have := (J.isFlasque n).preservesFilteredColimits
  have := (J.isFlasque (n + 1)).preservesFilteredColimits
  have h := isColimitOfPreserves (baseChange k A A' ⋙ J.X n) D.isColimit
  have h' := isColimitOfPreserves (baseChange k A A' ⋙ J.X (n + 1)) D.isColimit
  let T {E E' : CommAlgCat.{u} A} (f : E ⟶ E') : A' ⊗[A] E →ₐ[k] A' ⊗[A] E' :=
    (Algebra.TensorProduct.map (AlgHom.id A' A') f.hom).restrictScalars k
  have hT {E E' E'' : CommAlgCat.{u} A} (f : E ⟶ E') (g : E' ⟶ E'') :
      T (f ≫ g) = (T g).comp (T f) :=
    congr_arg (AlgHom.restrictScalars k) (Algebra.TensorProduct.map_id_comp _ _)
  obtain ⟨i, y, rfl⟩ : ∃ (i : I) (y : J.obj n (A' ⊗[A] D.diag.obj i)),
      J.map n (T (D.ι.app i)) y = x :=
    Concrete.isColimit_exists_rep _ h x
  obtain ⟨j, f, hf⟩ : ∃ (j : I) (f : i ⟶ j), J.map n (T (D.diag.map f)) (N • y) = 0 := by
    obtain ⟨j, f, hf⟩ := (IsColimit.eq_iff' h (N • y) 0).1
      ((map_nsmul (J.map n (T (D.ι.app i))) N y).trans (hNx.trans (map_zero _).symm))
    exact ⟨j, f, hf.trans (map_zero _)⟩
  obtain ⟨l, g, hg⟩ : ∃ (l : I) (g : i ⟶ l), J.map (n + 1) (T (D.diag.map g)) (J.d n _ y) = 0 := by
    obtain ⟨l, g, hg⟩ := (IsColimit.eq_iff' h' (J.d n _ y) 0).1
      ((J.d_map n _ y).symm.trans (hx.trans (map_zero _).symm))
    exact ⟨l, g, hg.trans (map_zero _)⟩
  obtain ⟨m, a, b, hab⟩ := IsFiltered.span f g
  refine ⟨D.diag.obj m, (D.ι.app m).hom, J.map n (T (D.diag.map (f ≫ a))) y, hD m, ?_, ?_, ?_⟩
  · rw [← map_nsmul, D.diag.map_comp, hT, J.map_comp, hf, map_zero]
  · rw [J.d_map, hab, D.diag.map_comp, hT, J.map_comp, hg, map_zero]
  · rw [← J.map_comp]
    exact congr_arg (fun φ => J.map n φ y) ((hT _ _).symm.trans (congr_arg T (D.w (f ≫ a))))

end StatementNotions.EtaleCohomology
