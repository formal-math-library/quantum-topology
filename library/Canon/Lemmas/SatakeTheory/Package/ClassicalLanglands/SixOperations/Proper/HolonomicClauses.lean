import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProperComparison
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations

/-!
# Adjunctions and proper maps for schemes over a field

The formal consequences for smooth varieties, in the form for smooth separated schemes of finite
type over a field: duality is an involution of holonomic complexes, `f_! ⊣ f^!` and `f^* ⊣ f_*`
there, and `f_! ≅ f_*` for proper `f`.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicInputs.nonempty_exceptional_iso_of_isProper`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

/-- An isomorphism of restricted functors, for the functors themselves. -/
def ιIsoOfLiftIso {A B : Type*} [Category* A] [Category* B] {PA : ObjectProperty A}
    {PB : ObjectProperty B} {F G : A ⥤ B} {hF : ∀ M : PA.FullSubcategory, PB (F.obj M.obj)}
    {hG : ∀ M : PA.FullSubcategory, PB (G.obj M.obj)}
    (e : PB.lift (PA.ι ⋙ F) hF ≅ PB.lift (PA.ι ⋙ G) hG) : PA.ι ⋙ F ≅ PA.ι ⋙ G :=
  (PB.liftCompιIso _ hF).symm ≪≫ Functor.isoWhiskerRight e PB.ι ≪≫ PB.liftCompιIso _ hG

/-- A statement about maps of smooth varieties, for maps of schemes over the field. The statement
is a variable here, so that the kernel does not compare the functors inside it. -/
theorem prop_of_forall_smoothVariety {k : Type u} [Field k]
    {motive : ∀ (Y Y' : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom],
      (Y ⟶ Y') → Prop}
    (h : ∀ (X X' : SmoothVariety k) (g : X ⟶ X'),
      @motive X.obj X'.obj X.property.1 X.property.2.1 X.property.2.2 X'.property.1 X'.property.2.1
        X'.property.2.2 g.hom)
    {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom] (f : Y ⟶ Y') :
    motive Y Y' f :=
  h ⟨Y, ‹_›, ‹_›, ‹_›⟩ ⟨Y', ‹_›, ‹_›, ‹_›⟩ (ObjectProperty.homMk f)

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

namespace HolonomicInputs

variable (I : HolonomicInputs P) {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
  [QuasiCompact Y'.hom] (f : Y ⟶ Y')

include I in
/-- **Proper maps: `f_! ≅ f_*` on holonomic complexes.** -/
theorem nonempty_exceptional_iso_of_isProper [IsAlgClosed k]
    (hline : ∀ V : SmoothVariety k, Nonempty
      (I.operations.bang (pullbackSnd (toPoint lineVariety) (toPoint V)) ≅
        I.operations.push (pullbackSnd (toPoint lineVariety) (toPoint V))))
    [IsProper f.left] :
    Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
      (holonomicComplexes Y).ι ⋙ directImage f) := by
  refine prop_of_forall_smoothVariety (motive := fun Y Y' _ _ _ _ _ _ f => IsProper f.left →
    Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
      (holonomicComplexes Y).ι ⋙ directImage f)) (fun X X' g _ => ?_) f ‹_›
  have : IsProper (toSchemeHom g) := ‹IsProper g.hom.left›
  obtain ⟨e⟩ : Nonempty (P.holBang g ≅ P.holPush g) :=
    I.operations.nonempty_bangIsoPush_of_isProper hline g
  exact ⟨ιIsoOfLiftIso e⟩

end HolonomicInputs

end SatakePackage.ClassicalLanglands.ProperComparison
