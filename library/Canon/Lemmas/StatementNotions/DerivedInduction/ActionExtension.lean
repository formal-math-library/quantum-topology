/-
Extending an action of chains along an inclusion of simplicial monoids.
-/
import Canon.Lemmas.StatementNotions.DerivedInduction.ExtendedAction

/-!
# Extensions of actions of chains

Let the chains of a simplicial monoid `E` act on a complex as in `ActionData.IsExtendedAction`, and
let `E` be a simplicial submonoid of `E'` such that the inclusion of the chains is a
quasi-isomorphism.  Then the action extends to the chains of `E'`.

## Main results

* `FurtherProofs.BlobAction.ActionData.IsExtendedAction.exists_extension`: the extension.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped MonObj
open FieldTheoryResults.BlobAction StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open StatementNotions.DerivedInduction

universe v w

noncomputable section

/-- A map that extends `h` up to homotopy along the inclusion `f` of a retract can be changed by a
homotopy to a map that extends `h`. -/
theorem HomologicalComplex.exists_comp_eq_of_homotopy {ι V : Type*} [Category* V] [Preadditive V]
    {c : ComplexShape ι} {X Y Z : HomologicalComplex V c} {f : X ⟶ Y} {r : Y ⟶ X} (hf : f ≫ r = 𝟙 X)
    {g : Y ⟶ Z} {h : X ⟶ Z} (H : Homotopy (f ≫ g) h) :
    ∃ g', f ≫ g' = h ∧ Nonempty (Homotopy g' g) := by
  refine ⟨g + r ≫ (h - f ≫ g), ?_, ⟨?_⟩⟩
  · rw [Preadditive.comp_add, reassoc_of% hf, add_sub_cancel]
  · exact ((Homotopy.refl g).add ((H.symm.equivSubZero.compLeft r).trans
      (Homotopy.ofEq Limits.comp_zero))).trans (Homotopy.ofEq (add_zero g))

namespace FurtherProofs.BlobAction.ActionData

variable {k : Type (max v w)} [CommRing k] {G : SimplicialObject GrpCat.{v}}

/-- The identity. -/
def Hom.id (D : ActionData.{v, w} k G) : D.Hom D (𝟙 G) where
  region := OrderHom.id
  region_mem _ h := h
  move_region _ _ := le_rfl
  app_mem_supp h := h
  mapB := .id _
  mapL := .id _
  quot_mapB _ _ _ := rfl
  push_mapL _ _ _ _ _ _ _ := rfl

variable {D : ActionData.{v, w} k G} {E E' : SimplicialObject MonCat.{v}}
  {j : G ⋙ forget₂ GrpCat MonCat ⟶ E} {ϑ : E ⟶ E'} {C : ChainComplex (ModuleCat.{max v w} k) ℕ}

theorem Hom.complex_id : (Hom.id D).complex = 𝟙 _ := by
  ext n x
  exact D.B.res_self n _ x

/-- **The action extends** to the chains of a larger simplicial monoid with the same homology. -/
theorem IsExtendedAction.exists_extension {φ : HomotopyEquiv C D.complex}
    {e : ((chainAlgebra.{v, w} k).obj E).X ⊗ C ⟶ C} (he : D.IsExtendedAction j φ.hom e)
    (hj : ∀ n, Function.Injective (j.app n)) (hϑ : ∀ n, Function.Injective (ϑ.app n))
    (h : QuasiIso ((chainAlgebra.{v, w} k).map j).hom)
    (h' : QuasiIso ((chainAlgebra.{v, w} k).map ϑ).hom) :
    ∃ e', D.IsExtendedAction (j ≫ ϑ) φ.hom e' ∧
      ((chainAlgebra.{v, w} k).map ϑ).hom ▷ C ≫ e' = e := by
  have hq : QuasiIso ((chainAlgebra.{v, w} k).map (j ≫ ϑ)).hom := by
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  obtain ⟨ψ, hψ⟩ := D.exists_isComparison
  obtain ⟨ω, hω⟩ := D.exists_homotopyEquiv_toExtendedModel (j := j ≫ ϑ)
    (fun n => (hϑ n).comp (hj n)) hq
  let χ := φ.trans (ψ.trans ω)
  let e₁ := transferredAction (D.extendedAct (j ≫ ϑ)) χ.hom χ.inv
  have he₁ : D.IsExtendedAction (j ≫ ϑ) φ.hom e₁ := ⟨ψ.hom, χ, hψ,
    ⟨Homotopy.ofEq (congrArg (φ.hom ≫ ψ.hom ≫ ·) hω)⟩, ⟨.refl _⟩⟩
  obtain ⟨H⟩ := he.naturality (Hom.id D) (ϑ := ϑ) (j' := j ≫ ϑ) rfl he₁ (𝟙 C)
    ⟨Homotopy.ofEq (by rw [Hom.complex_id]; simp)⟩
  obtain ⟨r, hr, -⟩ := exists_retraction_of_quasiIso (simplices.{v, w}.map ϑ)
    (fun n σ τ e => ULift.ext _ _ (hϑ n congr(ULift.down $e))) h'
  obtain ⟨e', he', ⟨H'⟩⟩ := HomologicalComplex.exists_comp_eq_of_homotopy
    (f := ((chainAlgebra.{v, w} k).map ϑ).hom ▷ C) (r := r ▷ C) (g := e₁) (h := e)
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ C) hr).trans (id_whiskerRight _ _)))
    ((Homotopy.ofEq (by rw [tensorHom_id])).trans (H.trans (Homotopy.ofEq (Category.comp_id _))))
  exact ⟨e', ⟨ψ.hom, χ, hψ, ⟨Homotopy.ofEq (congrArg (φ.hom ≫ ψ.hom ≫ ·) hω)⟩, ⟨H'⟩⟩, he'⟩

end FurtherProofs.BlobAction.ActionData

end
