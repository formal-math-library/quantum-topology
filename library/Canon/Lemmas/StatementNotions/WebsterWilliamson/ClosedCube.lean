import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CrossingCube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.SpectralMaps

/-!
# The cube of several open parts

Open parts of an abelian category are given, with the extension by zero, the restriction and the
direct image. For every set of indices there are objects that have support in the closed parts. The
localisation triangles of these open parts are the edges of a cube. The groups of maps from such an
object to a vertex of the cube are groups of maps between such objects.

## Main definitions and results

* `WebsterWilliamson.supportMap`, `WebsterWilliamson.closedRestriction`: the edges.
* `WebsterWilliamson.IsClosedFamily`: the families of objects with support in closed parts.
* `WebsterWilliamson.nonempty_closedCube_iso`: the groups of maps to the vertices.
-/

universe w v' v u' u

open CategoryTheory Limits DerivedCategory Opposite StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

variable {A : Type u} [Category.{v} A] [Abelian A]

section Maps

variable {B : Type u'} [Category.{v'} B] [Abelian B] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L)
  (adj' : L ⊣ R) [L.Additive] [HasDerivedCategory.{w} A] [EnoughInjectives A]

/-- The map from the derived sections with support in the closed part to all sections. -/
def supportMap [R.Additive] : (kernel adj'.unit).rightDerivedFunctorPlus ⟶ 𝟭 (Plus A) :=
  derivedMap (kernel.ι _) ≫ (rightDerivedIdIso _).hom

/-- The derived restriction of complexes to the closed part. -/
def closedRestriction [E.Additive] :
    𝟭 (Plus A) ⟶ (cokernel adj.counit).rightDerivedFunctorPlus :=
  (rightDerivedIdIso _).inv ≫ derivedMap (cokernel.π _)

end Maps

variable {ι : Type*} {B : ι → Type u'} [∀ c, Category.{v'} (B c)] {E R : ∀ c, B c ⥤ A}
  {L : ∀ c, A ⥤ B c} (adj : ∀ c, E c ⊣ L c) (adj' : ∀ c, L c ⊣ R c)

/-- A family of objects for the sets of indices, such that the object of a set is the restriction of
that of a smaller set to the closed parts of the additional indices. -/
def IsClosedFamily (P : Set ι ⥤ A) : Prop :=
  ∀ c Z, IsIso ((cokernel (adj c).counit).map (P.map (homOfLE (Set.subset_insert c Z)))) ∧
    (c ∈ Z → IsIso ((cokernel.π (adj c).counit).app (P.obj Z)))

variable {adj} [∀ c, Abelian (B c)] [∀ c, (E c).Additive] [∀ c, (L c).Additive]
  [∀ c, (R c).Additive] [∀ c Y, Mono ((adj c).counit.app Y)] [∀ c, IsIso (adj' c).counit]
  [HasDerivedCategory.{w} A] [EnoughInjectives A] {T : Type} [CommRing T] [Linear T A] {K : Type}
  [Field K] [Algebra T K] (Ω : Set K) (a : ℤ) {P Λ : Set ι ⥤ A} (t : P ⟶ P)
  {M : List (ι × Bool)}

/-- The groups of maps from the first object of a family to a vertex are those from the object of
the positive letters outside the vertex to the object of the negative letters in the vertex. -/
theorem nonempty_closedCube_iso (hP : IsClosedFamily adj P) (hΛ : IsClosedFamily adj Λ)
    (hM : M.Pairwise fun x y ↦ x.2 = true → y.2 = true) :
    Nonempty ((vertex (M.map (crossingLetter (fun c ↦ supportMap (adj' c)) fun c ↦
        closedRestriction (adj c)))).flip.obj ((Plus.singleFunctor A 0).obj (Λ.obj ∅)) ⋙
          eigenGroups Ω T a Plus.ι (t.app ∅) ≅
      (crossingSupport M).prod' (crossingRestriction M) ⋙ (𝟭 _).prod (Λ ⋙ singleFunctor A 0) ⋙
        spectralMaps Ω T t a) := by
  obtain ⟨e, -⟩ := exists_crossingCube_iso M (τ := fun c ↦ supportMap (adj' c))
    (η := fun c ↦ closedRestriction (adj c)) (Λ := Λ ⋙ Plus.singleFunctor A 0)
    (H := spectralFunctor Ω T t a Plus.ι)
    (fun c Z E ↦ isIso_spectralFunctor_map_app
      (bijective_single_comp (adj c) (adj' c) (hP c Z).1 E a))
    (fun c Z E hc ↦ isIso_spectralFunctor_obj_map
      (bijective_comp_support (adj c) (adj' c) ((hP c Z).2 hc) E a))
    (fun c Z hc ↦ isIso_app_single (adj c) (adj' c) ((hΛ c Z).2 hc))
    (fun c Z ↦ isIso_map_single (adj c) (adj' c) (hΛ c Z).1) hM
  exact ⟨Functor.isoWhiskerLeft _ (spectralFunctorObjIso t ∅).symm ≪≫ e ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (Functor.uncurry_obj_curry_obj _)) ≪≫
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm⟩

end WebsterWilliamson
