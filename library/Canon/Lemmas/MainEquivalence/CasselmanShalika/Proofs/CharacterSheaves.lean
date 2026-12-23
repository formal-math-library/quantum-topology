import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters

/-!
# Character sheaves on the line

The inverse image of a character sheaf under `x ↦ - x` is a character sheaf, and it is the inverse
for the tensor product.

## Main results

* `SatakeTheory.MainEquivalence.IsCharacterSheaf.exists_inverse`: the inverse.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry LanglandsSpectral Polynomial
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap toFinal)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

variable (k) in
/-- The points of the line as maps from polynomials. -/
def lineEvaluation : forget (CommAlgCat.{u} k) ⟶ coyoneda.obj (op (CommAlgCat.of k k[X])) where
  app A := ↾fun x : A => CommAlgCat.ofHom (aeval x)
  naturality A B f := by
    ext x
    exact CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))

variable (k) in
/-- The line as the spectrum of the polynomials. -/
def ofLine : (affineLine k).toBasedCategory ⥤ᵇ
    (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k[X])))).toBasedCategory :=
  ofFunctorMap (lineEvaluation k)

/-- The coordinate is inverse to the comparison. -/
theorem ofLine_comp_functionMap :
    (ofLine k).comp (functionMap (A := .of k k[X]) X) = .id _ := by
  have h : lineEvaluation k ≫
      coyonedaEquiv.symm (show (forget (CommAlgCat.{u} k)).obj (CommAlgCat.of k k[X]) from X) =
        𝟙 _ := by
    ext A x
    exact aeval_X x
  exact congrArg ofFunctorMap h

variable (k) in
/-- The map `x ↦ - x` of the line. -/
def lineNeg : (affineLine k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
  (ofLine k).comp (functionMap (A := .of k k[X]) (-X))

/-- Negative functions. -/
theorem functionMap_comp_lineNeg {A : CommAlgCat.{u} k} (a : A) :
    (functionMap a).comp (lineNeg k) = functionMap (-a) := by
  have h : (coyonedaEquiv.symm a ≫ lineEvaluation k) ≫
      coyonedaEquiv.symm (show (forget (CommAlgCat.{u} k)).obj (CommAlgCat.of k k[X]) from -X) =
        coyonedaEquiv.symm (show (forget (CommAlgCat.{u} k)).obj A from -a) := by
    refine coyonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact (map_neg _ _).trans (congrArg Neg.neg (aeval_X a))
  exact congrArg ofFunctorMap h

theorem lineNeg_comp_lineNeg : (lineNeg k).comp (lineNeg k) = .id _ := by
  refine (congrArg (BasedFunctor.comp (ofLine k))
    (functionMap_comp_lineNeg (A := .of k k[X]) (-X))).trans ?_
  rw [neg_neg]
  exact ofLine_comp_functionMap

variable [CharZero k]

/-- Inverse images along composites. -/
theorem colourPullback_deRhamMap_obj {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (A : sheafColours Z.deRham) : (colourPullback (deRhamMap F)).obj
      ((colourPullback (deRhamMap G)).obj A) = (colourPullback (deRhamMap (F.comp G))).obj A :=
  (colourPullback_obj_eq (φ' := 𝟙 _)
    ((LanglandsTheory.deRhamMap_comp_eq F G).trans (Category.id_comp _).symm) A).trans
      (colourPullback_id_obj _)

variable {e : sheafColours (affineLine k).deRham}

/-- **The inverse image of a character sheaf** under `x ↦ - x` is a character sheaf. -/
theorem IsCharacterSheaf.neg (he : IsCharacterSheaf e) :
    IsCharacterSheaf ((colourPullback (deRhamMap (lineNeg k))).obj e) where
  zero A := by
    rw [colourPullback_deRhamMap_obj, functionMap_comp_lineNeg, neg_zero]
    exact he.zero A
  add a a' := by
    simp only [colourPullback_deRhamMap_obj, functionMap_comp_lineNeg, neg_add]
    exact he.add (-a) (-a')
  subsingleton N := by
    let P := colourPullback (deRhamMap (lineNeg k))
    have hP : deRhamMap (lineNeg k) ≫ deRhamMap (lineNeg k) = 𝟙 _ :=
      (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap lineNeg_comp_lineNeg)
    obtain ⟨i, -⟩ := exists_colourPullback_id hP
    have : P.Faithful := .of_comp_iso i
    have h₁ : P.obj (P.obj e) = e := colourPullback_obj_eq_self hP e
    have h₂ : P.obj ((colourPullback (deRhamMap (toFinal _))).obj N) =
        (colourPullback (deRhamMap (toFinal _))).obj N :=
      colourPullback_deRhamMap_obj _ _ _
    have := he.subsingleton N
    refine ⟨fun f g => P.map_injective ?_⟩
    have h := Subsingleton.elim (eqToHom h₁.symm ≫ P.map f ≫ eqToHom h₂)
      (eqToHom h₁.symm ≫ P.map g ≫ eqToHom h₂)
    rwa [cancel_epi, cancel_mono] at h

/-- **Character sheaves are invertible**, and the inverse is a character sheaf. -/
theorem IsCharacterSheaf.exists_inverse (he : IsCharacterSheaf e) :
    ∃ e', IsCharacterSheaf e' ∧ Nonempty (e ⊗ e' ≅ 𝟙_ _) := by
  let u := colourPullback (deRhamMap (functionMap (A := .of k k[X]) X))
  let v := colourPullback (deRhamMap (ofLine k))
  let e' := (colourPullback (deRhamMap (lineNeg k))).obj e
  have h : deRhamMap (ofLine k) ≫ deRhamMap (functionMap (A := .of k k[X]) X) = 𝟙 _ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap ofLine_comp_functionMap)
  obtain ⟨i⟩ := he.add (A := .of k k[X]) X (-X)
  rw [add_neg_cancel] at i
  obtain ⟨j⟩ := he.zero (.of k k[X])
  have h' : u.obj e' = (colourPullback (deRhamMap (functionMap (A := .of k k[X]) (-X)))).obj e := by
    rw [← functionMap_comp_lineNeg]
    exact colourPullback_deRhamMap_obj _ _ _
  have a : u.obj (e ⊗ e') ≅ 𝟙_ _ :=
    (Functor.Monoidal.μIso u e e').symm ≪≫ eqToIso (congrArg (u.obj e ⊗ ·) h') ≪≫ i.symm ≪≫ j
  exact ⟨e', he.neg, ⟨eqToIso (colourPullback_obj_eq_self h (e ⊗ e')).symm ≪≫ v.mapIso a ≪≫
    (Functor.Monoidal.εIso v).symm⟩⟩

end SatakeTheory.MainEquivalence

end
