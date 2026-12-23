import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.Scalars.OperatorScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.SectionScalars

/-!
# Scalars of one factor of a tensor product

In the monoidal homotopy category of a symmetric monoidal infinity-category with multiplication by
scalars, multiplication of one factor of a tensor product by a scalar is that of the product.  So it
is for quasi-coherent sheaves on a prestack.

## Main results

* `SatakeTheory.Scaling.tensorMap_comp`: symmetric monoidal infinity-categories.
* `SatakeTheory.whiskerRight_sectionScalar_comp`: quasi-coherent sheaves.
-/

universe u v w

open CategoryTheory MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory

namespace Scaling

variable {K : Type v} [CommMonoid K] {E : SSet.{w}} {q : E ⟶ nerve FinPtd.{w}} (S : Scaling K q)

/-- Multiplication by scalars followed by an arrow to an object over one position. -/
theorem scalarMap_comp_of_isHomLift {x y : ((truncation 2).obj E).HomotopyCategory} {f : x ⟶ y}
    {n : ℕ} {α : FinPtd.of.{w} n ⟶ FinPtd.of 1} (hf : (indexFunctor q).IsHomLift α f)
    {c : Fin n → K} {d : K} (hd : pushScalars α c = fun _ => d) :
    S.scalarMap x (fun i => extendScalars c i) ≫ f = f ≫ S.scalarMap y fun _ => d := by
  refine (S.scalarMap_comp f _).trans (congrArg (fun c => f ≫ S.scalarMap y c) ?_)
  refine (pushScalars_of_isHomLift hf c).trans (funext fun j => ?_)
  rw [hd]
  exact extendScalars_const
    (congrArg FinPtd.card (IsHomLift.codomain_eq (indexFunctor q) α f)) d j

/-- **Multiplication of a factor by a scalar** is that of the product. -/
theorem tensorMap_comp (hP : IsOperatorCategory (indexFunctor q)) {x y z : Colour (indexFunctor q)}
    {u : x ⟶ x} {v : z ⟶ z} {c : K} (hu : u.1 = S.scalarMap x.1 fun _ => c)
    (hv : v.1 = S.scalarMap z.1 fun _ => c) (f : tensorColour hP x y ⟶ z) :
    tensorMap hP u (𝟙 y) ≫ f = f ≫ v := by
  obtain ⟨ha, hπ⟩ := pairObj_spec hP x y
  let s : pairObj hP x y ⟶ pairObj hP x y :=
    S.scalarMap _ fun i => extendScalars (![c, 1] : Fin 2 → K) i
  have h₀ : s ≫ pairFst hP x y = pairFst hP x y ≫ u.1 := by
    rw [hu]
    exact S.scalarMap_comp_of_isHomLift (hπ 0).toIsHomLift (pushScalars_rho 0 _)
  have h₁ : s ≫ pairSnd hP x y = pairSnd hP x y ≫ (𝟙 y : y ⟶ y).1 := by
    rw [colourHom_id_val, ← S.scalarMap_one]
    exact S.scalarMap_comp_of_isHomLift (hπ 1).toIsHomLift (pushScalars_rho 1 _)
  have hm : (indexFunctor q).IsHomLift (FinPtd.fold.{w} 2) (mul hP x y ≫ f.1) := by
    have h : selection (mul hP x y ≫ f.1) = eqToHom ha ≫ FinPtd.fold.{w} 2 :=
      (selection_comp_colourHom _ f).trans (selection_liftOp hP _ _)
    exact IsHomLift.of_fac _ _ _ ha z.2 (((eqToHom_trans_assoc ha.symm ha _).trans
      (Category.id_comp _)).symm.trans (congrArg (eqToHom ha.symm ≫ ·) h.symm))
  refine tensorColour_hom_ext hP ?_
  rw [colourHom_comp_val, combine_tensorMap_assoc, combine_eq hP _ h₀ h₁, combine_pairProj,
    colourHom_comp_val, hv, Category.assoc, ← Category.assoc (mul hP x y)]
  exact S.scalarMap_comp_of_isHomLift hm ((pushScalars_fold _).trans (by simp))

end Scaling

/-- **Multiplication of a factor by a scalar** is that of the product. -/
theorem whiskerRight_sectionScalar_comp {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {M N K : qcohHo.obj (op Y)} (f : (toSheafColours Y).obj M ⊗ (toSheafColours Y).obj N ⟶
      (toSheafColours Y).obj K) (c : k) :
    (toSheafColours Y).map (sectionScalar M c) ▷ _ ≫ f =
      f ≫ (toSheafColours Y).map (sectionScalar K c) :=
  (sectionScaling (dgPoints.algebra Y)).tensorMap_comp
    (isOperatorCategory_homotopyIndex (sheafTensor Y))
      ((sectionScaling (dgPoints.algebra Y)).map_fibre_scalarMap M _)
        ((sectionScaling (dgPoints.algebra Y)).map_fibre_scalarMap K _) f

end SatakeTheory

end
