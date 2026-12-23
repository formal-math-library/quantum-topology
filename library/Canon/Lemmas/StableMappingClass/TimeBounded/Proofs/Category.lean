import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.StableMappingClass.TimeBounded.Proofs.Squeeze
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Families with bounded times

The families of objects with bounded time form a full simplicial subcategory of the positive
boundary category.  Squeezing the times deforms each space of chains into the chains of such
families, so the inclusion induces a weak homotopy equivalence of classifying spaces.

## Main definitions

* `StableMappingClass.TimeBounded.boundedCategory F E d`, with
  `StableMappingClass.TimeBounded.boundedInclusion F E d`.

## Main results

* `StableMappingClass.TimeBounded.isWeakEquivalence_boundedClassifyingMap`
-/

open CategoryTheory Bundle HigherBord HigherCat CobordismProgram Opposite Simplicial
open StableMappingClass.PositiveBoundary

noncomputable section

namespace StableMappingClass.TimeBounded

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ}

/-- The families over the simplex with morphisms of positive boundary. -/
abbrev PositiveObj (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (d l : ℕ) : Type :=
  WideSubcategory (IsPositive (F := F) (E := E) (d := d) (l := l))

/-- The time of a family of objects is bounded. -/
def IsTimeBounded : ObjectProperty (PositiveObj F E d l) := fun A =>
  ∃ C : ℝ, ∀ s, |A.obj.time s| ≤ C

/-- The families with bounded times. -/
abbrev BoundedObj (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (d l : ℕ) : Type :=
  (IsTimeBounded (F := F) (E := E) (d := d) (l := l)).FullSubcategory

/-- The inclusion of the families with bounded times. -/
abbrev boundedι : BoundedObj F E d l ⥤ PositiveObj F E d l :=
  (IsTimeBounded (F := F) (E := E) (d := d) (l := l)).ι

/-- Two functors into the families with bounded times that agree after the inclusion are
equal. -/
theorem functor_ext_bounded {C : Type*} [Category C] {G G' : C ⥤ BoundedObj F E d l}
    (h : G ⋙ boundedι = G' ⋙ boundedι) : G = G' := by
  have hobj : ∀ A, G.obj A = G'.obj A := fun A =>
    ObjectProperty.FullSubcategory.ext (Functor.congr_obj h A)
  refine CategoryTheory.Functor.ext hobj fun A B g => boundedι.map_injective ?_
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom h g

/-- Pullback of families with bounded times. -/
def boundedPullback (f : Fin (m + 1) → Fin (l + 1)) : BoundedObj F E d l ⥤ BoundedObj F E d m :=
  ObjectProperty.lift _ (boundedι ⋙ positivePullback f) fun A =>
    A.property.imp fun _ h s => h (ExtSimplex.map f s)

/-- Squeezing, on morphisms with positive boundary. -/
def positiveSqueeze (c : Fin (l + 1) → ℝ) : PositiveObj F E d l ⥤ PositiveObj F E d l where
  obj A := ⟨squeezeObj c A.obj⟩
  map g := ⟨(squeezeFunctor c).map g.hom, isPositive_squeeze c g.property⟩
  map_id A := WideSubcategory.hom_ext _ ((squeezeFunctor c).map_id A.obj)
  map_comp g h := WideSubcategory.hom_ext _ ((squeezeFunctor c).map_comp g.hom h.hom)

/-- Squeezing by zero is the identity. -/
theorem positiveSqueeze_zero :
    positiveSqueeze (F := F) (E := E) (d := d) (l := l) (fun _ => 0) = 𝟭 _ :=
  functor_ext_wide (congrArg (fun G => wideSubcategoryInclusion
    (IsPositive (F := F) (E := E) (d := d) (l := l)) ⋙ G) squeezeFunctor_zero)

/-- Squeezing is natural in the simplex. -/
theorem positiveSqueeze_pullback (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    positiveSqueeze (F := F) (E := E) (d := d) c ⋙ positivePullback f =
      positivePullback f ⋙ positiveSqueeze (c ∘ f) :=
  functor_ext_wide (congrArg (fun G => wideSubcategoryInclusion
    (IsPositive (F := F) (E := E) (d := d) (l := l)) ⋙ G) (squeezeFunctor_pullback f c))

/-- Squeezing with weight one makes every family bounded. -/
def squeezeToBounded (l : ℕ) : PositiveObj F E d l ⥤ BoundedObj F E d l :=
  ObjectProperty.lift _ (positiveSqueeze fun _ => 1) fun A =>
    ⟨1, fun s => by
      change |squeeze (weight (fun _ => 1) s) (A.obj.time s)| ≤ 1
      rw [weight_one]
      exact abs_squeeze_one_le _⟩

/-- Squeezing keeps bounded times. -/
def boundedSqueeze (c : Fin (l + 1) → ℝ) : BoundedObj F E d l ⥤ BoundedObj F E d l :=
  ObjectProperty.lift _ (boundedι ⋙ positiveSqueeze c) fun A =>
    A.property.imp fun _ h s => (abs_squeeze_le (weight_nonneg c s) _).trans (h s)

variable (F E)

/-- The full simplicial subcategory of the positive boundary category on the families with
bounded times. -/
def boundedCategory (d : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (BoundedObj F E d L.unop.len)
  map f := (boundedPullback f.unop.toOrderHom).toCatHom
  map_id L := Cat.Hom.ext (functor_ext_bounded (congrArg
    (fun G => boundedι ⋙ G) (congrArg Cat.Hom.toFunctor ((positiveCategory F E d).map_id L))))
  map_comp f g := Cat.Hom.ext (functor_ext_bounded (congrArg
    (fun G => boundedι ⋙ G) (congrArg Cat.Hom.toFunctor ((positiveCategory F E d).map_comp f g))))

/-- The inclusion of the families with bounded times. -/
def boundedInclusion (d : ℕ) : boundedCategory F E d ⟶ positiveCategory F E d where
  app L := (boundedι (F := F) (E := E) (d := d) (l := L.unop.len)).toCatHom
  naturality _ _ _ := rfl

/-- The nerve of the category of families with bounded times, as a simplicial space. -/
abbrev boundedNerve (d : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (boundedCategory F E d ⋙ nerveFunctor).flip

/-- The map of nerves of the inclusion. -/
abbrev boundedNerveInclusion (d : ℕ) : boundedNerve F E d ⟶ positiveNerve F E d :=
  (CategoryTheory.flipFunctor _ _ _).map
    (Functor.whiskerRight (boundedInclusion F E d) nerveFunctor)

/-- The classifying space of the category of families with bounded times. -/
def boundedClassifyingSpace (d : ℕ) : SSet.{0} :=
  (realisation 1).obj ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ boundedNerve F E d)

/-- The map of classifying spaces of the inclusion. -/
def boundedClassifyingMap (d : ℕ) :
    boundedClassifyingSpace F E d ⟶ positiveClassifyingSpace F E d :=
  (realisation 1).map (Functor.whiskerLeft _ (boundedNerveInclusion F E d))

/-- The values at the vertices given by a simplex of the interval. -/
def vertexValues {L : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv x).toOrderHom j : ℕ) : ℝ)

/-- Squeezing chains onto chains of bounded families, in one degree. -/
def squeezeChains (P : SimplexCategoryᵒᵖ) (d : ℕ) :
    (positiveNerve F E d).obj P ⟶ (boundedNerve F E d).obj P where
  app L := TypeCat.ofHom fun x => x ⋙ squeezeToBounded L.unop.len
  naturality L L' f := by
    ext x : 3
    exact congrArg (x ⋙ ·) (functor_ext_bounded
      (G := positivePullback f.unop.toOrderHom ⋙ squeezeToBounded L'.unop.len)
      (G' := squeezeToBounded L.unop.len ⋙ boundedPullback f.unop.toOrderHom)
      (positiveSqueeze_pullback f.unop.toOrderHom fun _ => 1).symm)

/-- The homotopy from the identity of the chains to squeezing them. -/
def squeezeHomotopy (P : SimplexCategoryᵒᵖ) (d : ℕ) :
    SSet.Homotopy (𝟙 ((positiveNerve F E d).obj P))
      (squeezeChains F E P d ≫ (boundedNerveInclusion F E d).app P) where
  h :=
    { app := fun L => TypeCat.ofHom fun x :
          ComposableArrows (PositiveObj F E d L.unop.len) P.unop.len × _ =>
        x.1 ⋙ positiveSqueeze (vertexValues x.2)
      naturality := fun L L' f => by
        ext x : 3
        exact congrArg (x.1 ⋙ ·)
          (positiveSqueeze_pullback f.unop.toOrderHom (vertexValues x.2)).symm }
  h₀ := by
    ext L x : 4
    exact (congrArg (fun c => x ⋙ positiveSqueeze c) (funext fun _ => Nat.cast_zero)).trans
      (congrArg (x ⋙ ·) positiveSqueeze_zero)
  h₁ := by
    ext L x : 4
    exact congrArg (fun c => x ⋙ positiveSqueeze c) (funext fun _ => Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The same homotopy inside the chains of bounded families. -/
def boundedSqueezeHomotopy (P : SimplexCategoryᵒᵖ) (d : ℕ) :
    SSet.Homotopy (𝟙 ((boundedNerve F E d).obj P))
      ((boundedNerveInclusion F E d).app P ≫ squeezeChains F E P d) where
  h :=
    { app := fun L => TypeCat.ofHom fun x :
          ComposableArrows (BoundedObj F E d L.unop.len) P.unop.len × _ =>
        x.1 ⋙ boundedSqueeze (vertexValues x.2)
      naturality := fun L L' f => by
        ext x : 3
        exact congrArg (x.1 ⋙ ·) (functor_ext_bounded
          (G := boundedPullback f.unop.toOrderHom ⋙
            boundedSqueeze (vertexValues x.2 ∘ f.unop.toOrderHom))
          (G' := boundedSqueeze (vertexValues x.2) ⋙ boundedPullback f.unop.toOrderHom)
          (congrArg (boundedι ⋙ ·)
          (positiveSqueeze_pullback f.unop.toOrderHom (vertexValues x.2)).symm)) }
  h₀ := by
    ext L x : 4
    exact congrArg (x ⋙ ·) (functor_ext_bounded (G' := 𝟭 _) (congrArg (boundedι ⋙ ·)
      ((congrArg positiveSqueeze (funext fun _ => Nat.cast_zero)).trans positiveSqueeze_zero)))
  h₁ := by
    ext L x : 4
    exact congrArg (x ⋙ ·) (functor_ext_bounded (G := boundedSqueeze fun _ => ((1 : ℕ) : ℝ))
      (G' := boundedι ⋙ squeezeToBounded L.unop.len) (congrArg (boundedι ⋙ ·)
      (congrArg positiveSqueeze (funext fun _ => Nat.cast_one))))
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- In each degree the inclusion of the chains of bounded families is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_boundedNerveInclusion (d : ℕ) (P : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((boundedNerveInclusion F E d).app P) :=
  isWeakEquivalence_of_homotopyInverse _ (squeezeChains F E P d)
    (HomotopyClass.mk_eq_of_homotopy (boundedSqueezeHomotopy F E P d)).symm
    (HomotopyClass.mk_eq_of_homotopy (squeezeHomotopy F E P d)).symm

/-- **Bounded times suffice**: the classifying space of the families with bounded times maps by a
weak homotopy equivalence to that of the positive boundary category. -/
theorem isWeakEquivalence_boundedClassifyingMap (d : ℕ) :
    IsWeakEquivalence (boundedClassifyingMap F E d) :=
  Bisimplicial.isWeakEquivalence_diag_map (boundedNerveInclusion F E d)
    (isWeakEquivalence_boundedNerveInclusion F E d)

end StableMappingClass.TimeBounded
