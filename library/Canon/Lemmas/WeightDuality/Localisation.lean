import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# Exact functors and localisations of abelian categories

An exact functor with an exact left adjoint commutes with localisations of abelian categories, if it
respects the objects that they kill.

## Main results

* `WeightDuality.nonempty_localisation_comp_iso`
-/

open CategoryTheory Limits Functor

noncomputable section

namespace WeightDuality

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B']

/-- An exact functor inverts the morphisms that a second exact functor inverts, if it vanishes where
the second one does. -/
theorem isIso_map_of_kernel_le {F : A ⥤ B} {F' : A ⥤ B'} [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    (h : F.kernel ≤ F'.kernel) {X Y : A} (f : X ⟶ Y) [IsIso (F.map f)] : IsIso (F'.map f) :=
  (F.kernel.isoModSerre_isInvertedBy_iff F').2 h f <| by
    rw [Abelian.isoModSerre_kernel_eq_inverseImage_isomorphisms]
    exact ‹IsIso (F.map f)›

variable {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R')
  {G : A' ⥤ A} {T : A ⥤ A'} (adjT : G ⊣ T) [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

include adj adj' adjT

omit [Abelian A] in
/-- The values of a right adjoint are local objects of a localisation, if the objects that it kills
have no maps to them. -/
theorem isIso_unit_of_forall_eq_zero [R'.Full] [R'.Faithful] {M : B}
    (h : ∀ Y, L'.kernel Y → ∀ M (f : Y ⟶ T.obj (R.obj M)), f = 0) :
    IsIso (adj'.unit.app (T.obj (R.obj M))) := by
  let adj₁ : G ⋙ L ⊣ R ⋙ T := adjT.comp adj
  have := comp_preservesFiniteLimits G L
  have := comp_preservesFiniteColimits G L
  let η := adj'.unit.app (T.obj (R.obj M))
  have hη : IsIso (L'.map η) := inferInstance
  have := isIso_map_of_kernel_le (F := L') (F' := G ⋙ L) (fun Y hY ↦ by
    refine (IsZero.iff_id_eq_zero _).2 ((adj₁.homEquiv _ _).injective ?_)
    exact (h Y hY _ _).trans (h Y hY _ _).symm) η
  let r := adj₁.homEquiv _ _ (inv ((G ⋙ L).map η) ≫ (adj₁.homEquiv _ M).symm (𝟙 _))
  have hr : η ≫ r = 𝟙 _ := by
    refine (adj₁.homEquiv_naturality_left _ _).symm.trans ?_
    rw [IsIso.hom_inv_id_assoc]
    exact Equiv.apply_symm_apply _ _
  let : Reflective R' := ⟨L', adj'⟩
  have : IsSplitMono ((reflectorAdjunction R').unit.app (T.obj (R.obj M))) := ⟨⟨⟨r, hr⟩⟩⟩
  exact mem_essImage_of_unit_isSplitMono.unit_isIso

/-- An exact functor with an exact left adjoint commutes with localisations, if it respects the
objects that they kill. -/
theorem nonempty_localisation_comp_iso [R.Full] [R.Faithful] [R'.Full] [R'.Faithful]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (h : L.kernel ≤ (T ⋙ L').kernel)
    (h' : ∀ Y, L'.kernel Y → ∀ M (f : Y ⟶ T.obj (R.obj M)), f = 0) :
    Nonempty ((L ⋙ R) ⋙ T ≅ T ⋙ L' ⋙ R') := by
  have := comp_preservesFiniteLimits T L'
  have := comp_preservesFiniteColimits T L'
  let a : T ⋙ L' ⋙ R' ⟶ ((L ⋙ R) ⋙ T) ⋙ L' ⋙ R' :=
    whiskerRight adj.unit ((T ⋙ L') ⋙ R')
  let b : (L ⋙ R) ⋙ T ⟶ ((L ⋙ R) ⋙ T) ⋙ L' ⋙ R' := whiskerLeft ((L ⋙ R) ⋙ T) adj'.unit
  have ha (X : A) : IsIso (a.app X) := by
    have : IsIso (L.map (adj.unit.app X)) := inferInstance
    have := isIso_map_of_kernel_le h (adj.unit.app X)
    exact inferInstanceAs (IsIso (R'.map ((T ⋙ L').map (adj.unit.app X))))
  have hb (X : A) : IsIso (b.app X) := isIso_unit_of_forall_eq_zero adj adj' adjT h'
  have := NatIso.isIso_of_isIso_app a
  have := NatIso.isIso_of_isIso_app b
  exact ⟨asIso b ≪≫ (asIso a).symm⟩

end WeightDuality
