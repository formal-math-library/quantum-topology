import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialPseudofunctors
import Canon.Lemmas.StatementNotions.Supercohomology.UnsignedCells

/-!
# Towers of enlargements

Let the objects `X` of a simplicial category `W` have enlargements `L X`, which commute with
restriction only up to isomorphism.  The towers of objects, each of which is an enlargement of the
one before, form an equivalent simplicial category.  On it the enlargement is strict: it leaves out
the first object of a tower.

## Main definitions

* `HigherFusion.SimplicialEnlargement W`: enlargements of the objects of `W`.
* `HigherFusion.SimplicialEnlargement.towers`: the simplicial category of towers.
* `HigherFusion.SimplicialEnlargement.shift`: the strict enlargement of towers.

## Main results

* `HigherFusion.SimplicialEnlargement.isEquivariantWeakEquivalence_bottom`: towers are equivalent to
  objects.
* `HigherFusion.SimplicialCells.isWeakEquivalence_comapTotal`: cells on towers are equivalent to
  cells on objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion.SimplicialTransformation
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

/-- Enlargements of the objects of a simplicial category, which commute with restriction up to
isomorphism. -/
structure SimplicialEnlargement (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) extends
    SimplicialPseudofunctor W W where
  /-- The map from an object to its enlargement. -/
  unit (n : SimplexCategoryᵒᵖ) : 𝟭 _ ⟶ functor n
  unit_restrict {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (X : (W.obj m).carrier) :
    (unit n).app ((W.map φ).1.obj X) ≫ (restrict φ).hom.app X = (W.map φ).1.map ((unit m).app X)

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}}

namespace SimplicialEnlargement

variable (L : SimplicialEnlargement W)

/-- A tower: objects, each of which is an enlargement of the one before. -/
structure Tower (n : SimplexCategoryᵒᵖ) where
  /-- The objects. -/
  obj : ℕ → (W.obj n).carrier
  /-- An object is an enlargement of the one before. -/
  iso (i : ℕ) : (L.functor n).obj (obj i) ≅ obj (i + 1)

namespace Tower

variable {L} {m n : SimplexCategoryᵒᵖ}

theorem ext_heq {S T : L.Tower n} (h : ∀ i, S.obj i = T.obj i)
    (h' : ∀ i, (S.iso i).hom ≍ (T.iso i).hom) : S = T := by
  obtain ⟨X, a⟩ := S
  obtain ⟨Y, b⟩ := T
  obtain rfl : X = Y := funext h
  exact congrArg (mk X) (funext fun i => Iso.ext (eq_of_heq (h' i)))

instance : Category (L.Tower n) where
  Hom S T := S.obj 0 ⟶ T.obj 0
  id T := 𝟙 (T.obj 0)
  comp f g := f ≫ g

/-- The map of the first objects. -/
def base {S T : L.Tower n} (f : S ⟶ T) : S.obj 0 ⟶ T.obj 0 := f

theorem hom_heq {S T S' T' : L.Tower n} (hS : S = S') (hT : T = T') {f : S ⟶ T} {g : S' ⟶ T'}
    (h : base f ≍ base g) : f ≍ g := by
  subst hS hT
  exact h

/-- The restriction of a tower. -/
def restrict (φ : m ⟶ n) (T : L.Tower m) : L.Tower n where
  obj i := (W.map φ).1.obj (T.obj i)
  iso i := (L.restrict φ).app (T.obj i) ≪≫ (W.map φ).1.mapIso (T.iso i)

theorem restrict_id (T : L.Tower n) : T.restrict (𝟙 n) = T := by
  have e : (W.map (𝟙 n)).1 = 𝟭 _ := congrArg Subtype.val (W.map_id n)
  refine ext_heq (fun i => Functor.congr_obj e (T.obj i)) fun i => ?_
  refine (comp_heq (congrArg (L.functor n).obj (Functor.congr_obj e _)) (Functor.congr_obj e _)
    (Functor.congr_obj e _) (L.restrict_id (T.obj i)) (Functor.hcongr_hom e (T.iso i).hom)).trans ?_
  exact heq_of_eq (Category.id_comp _)

theorem restrict_comp {l : SimplexCategoryᵒᵖ} (φ : l ⟶ m) (ψ : m ⟶ n) (T : L.Tower l) :
    T.restrict (φ ≫ ψ) = (T.restrict φ).restrict ψ := by
  have e : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 := congrArg Subtype.val (W.map_comp φ ψ)
  refine ext_heq (fun i => Functor.congr_obj e (T.obj i)) fun i => ?_
  refine (comp_heq (congrArg (L.functor n).obj (Functor.congr_obj e _)) (Functor.congr_obj e _)
    (Functor.congr_obj e _) (L.restrict_comp φ ψ (T.obj i))
      (Functor.hcongr_hom e (T.iso i).hom)).trans (heq_of_eq ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((W.map ψ).1.map_comp _ _).symm

end Tower

/-- The simplicial category of towers. -/
def towers : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u} where
  obj n :=
    { carrier := L.Tower n
      involution :=
        { app T := (W.obj n).involution.app (T.obj 0)
          naturality f := (W.obj n).involution.naturality f
          square T := (W.obj n).involution.square (T.obj 0) } }
  map φ := ⟨{ obj := fun T => T.restrict φ
              map := fun f => (W.map φ).1.map f
              map_id := fun T => (W.map φ).1.map_id (T.obj 0)
              map_comp := fun f g => (W.map φ).1.map_comp f g }, fun T => (W.map φ).2 (T.obj 0)⟩
  map_id n := by
    have e : (W.map (𝟙 n)).1 = 𝟭 _ := congrArg Subtype.val (W.map_id n)
    exact Subtype.ext (Functor.hext Tower.restrict_id fun S T f =>
      Tower.hom_heq S.restrict_id T.restrict_id (Functor.hcongr_hom e (Tower.base f)))
  map_comp φ ψ := by
    have e : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 := congrArg Subtype.val (W.map_comp φ ψ)
    exact Subtype.ext (Functor.hext (Tower.restrict_comp φ ψ) fun S T f =>
      Tower.hom_heq (S.restrict_comp φ ψ) (T.restrict_comp φ ψ)
        (Functor.hcongr_hom e (Tower.base f)))

/-- The first objects of towers. -/
def bottom : L.towers ⟶ W where
  app n := ⟨{ obj := fun T => T.obj 0, map := fun f => Tower.base f }, fun _ => rfl⟩

/-- The tower of the iterated enlargements of an object. -/
def iterate {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier) : L.Tower n where
  obj i := (L.functor n).obj^[i] X
  iso i := eqToIso (Function.iterate_succ_apply' _ i X).symm

/-- **Towers are equivalent to objects.** -/
theorem isEquivariantWeakEquivalence_bottom : IsEquivariantWeakEquivalence
    (Superspace.diagonal.map (Functor.whiskerRight L.bottom InvolutiveCat.superspace)) := by
  refine Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun n => ?_
  let F : L.Tower n ⥤ (W.obj n).carrier := (L.bottom.app n).1
  have : F.Full := ⟨fun f => ⟨f, rfl⟩⟩
  have : F.Faithful := ⟨fun h => h⟩
  have : F.EssSurj := ⟨fun X => ⟨L.iterate X, ⟨Iso.refl X⟩⟩⟩
  have : F.IsEquivalence := { }
  exact isWeakEquivalence_nerveMap_of_isEquivalence F

namespace Tower

variable {L} {m n : SimplexCategoryᵒᵖ}

/-- A tower without its first object. -/
def tail (T : L.Tower n) : L.Tower n where
  obj i := T.obj (i + 1)
  iso i := T.iso (i + 1)

/-- The map of the second objects. -/
def tailMap {S T : L.Tower n} (f : S ⟶ T) : S.tail ⟶ T.tail :=
  (show S.obj 1 ⟶ T.obj 1 from (S.iso 0).inv ≫ (L.functor n).map (base f) ≫ (T.iso 0).hom)

theorem tailMap_id (T : L.Tower n) : tailMap (𝟙 T) = 𝟙 T.tail := by
  change (T.iso 0).inv ≫ (L.functor n).map (𝟙 (T.obj 0)) ≫ (T.iso 0).hom = 𝟙 (T.obj 1)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

theorem tailMap_comp {S T U : L.Tower n} (f : S ⟶ T) (g : T ⟶ U) :
    tailMap (f ≫ g) = tailMap f ≫ tailMap g := by
  change (S.iso 0).inv ≫ (L.functor n).map (base f ≫ base g) ≫ (U.iso 0).hom =
    ((S.iso 0).inv ≫ (L.functor n).map (base f) ≫ (T.iso 0).hom) ≫
      (T.iso 0).inv ≫ (L.functor n).map (base g) ≫ (U.iso 0).hom
  simp

/-- The map from the first to the second object. -/
def toTail (T : L.Tower n) : T ⟶ T.tail :=
  (show T.obj 0 ⟶ T.obj 1 from (L.unit n).app (T.obj 0) ≫ (T.iso 0).hom)

theorem toTail_naturality {S T : L.Tower n} (f : S ⟶ T) : f ≫ toTail T = toTail S ≫ tailMap f := by
  change base f ≫ (L.unit n).app (T.obj 0) ≫ (T.iso 0).hom =
    ((L.unit n).app (S.obj 0) ≫ (S.iso 0).hom) ≫
      (S.iso 0).inv ≫ (L.functor n).map (base f) ≫ (T.iso 0).hom
  have h := (L.unit n).naturality (base f)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h

/-- Restriction commutes with the map of the second objects. -/
theorem restrict_tailMap (φ : m ⟶ n) {S T : L.Tower m} (f : S ⟶ T) :
    (L.towers.map φ).1.map (tailMap f) = tailMap ((L.towers.map φ).1.map f) := by
  change (W.map φ).1.map ((S.iso 0).inv ≫ (L.functor m).map (base f) ≫ (T.iso 0).hom) =
    ((L.restrict φ).app (S.obj 0) ≪≫ (W.map φ).1.mapIso (S.iso 0)).inv ≫
      (L.functor n).map ((W.map φ).1.map (base f)) ≫
        ((L.restrict φ).app (T.obj 0) ≪≫ (W.map φ).1.mapIso (T.iso 0)).hom
  have h : (L.functor n).map ((W.map φ).1.map (base f)) ≫ (L.restrict φ).hom.app (T.obj 0) =
      (L.restrict φ).hom.app (S.obj 0) ≫ (W.map φ).1.map ((L.functor m).map (base f)) :=
    (L.restrict φ).hom.naturality (base f)
  simp [reassoc_of% h]

theorem restrict_toTail (φ : m ⟶ n) (T : L.Tower m) :
    (L.towers.map φ).1.map (toTail T) = toTail (T.restrict φ) := by
  change (W.map φ).1.map ((L.unit m).app (T.obj 0) ≫ (T.iso 0).hom) =
    (L.unit n).app ((W.map φ).1.obj (T.obj 0)) ≫ (L.restrict φ).hom.app (T.obj 0) ≫
      (W.map φ).1.map (T.iso 0).hom
  rw [← Category.assoc, L.unit_restrict]
  exact (W.map φ).1.map_comp _ _

end Tower

/-- The enlargement of towers: the first object is left out. -/
def shift : forgetInvolution L.towers ⟶ forgetInvolution L.towers where
  app _ := ⟨{ obj := fun T => Tower.tail (L := L) T
              map := fun f => Tower.tailMap (L := L) f
              map_id := fun T => Tower.tailMap_id (L := L) T
              map_comp := fun f g => Tower.tailMap_comp (L := L) f g },
    fun T => Tower.tailMap_id (L := L) T⟩
  naturality _ _ φ := Subtype.ext (Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (Tower.restrict_tailMap φ f).symm)

/-- The map from a tower to its enlargement. -/
def shiftUnit : SimplicialTransformation (𝟙 (forgetInvolution L.towers)) L.shift where
  app _ := { app := fun T => Tower.toTail (L := L) T
             naturality := fun _ _ f => Tower.toTail_naturality (L := L) f }
  map φ T := heq_of_eq (Tower.restrict_toTail φ T)

end SimplicialEnlargement

/-- Pulling cells back along a functor that is fully faithful and surjective on objects changes
nothing, up to weak equivalence. -/
theorem SimplicialCells.isWeakEquivalence_comapTotal {V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}}
    (C : SimplicialCells W) (Φ : V ⟶ W) (h₁ : ∀ n, (Φ.app n).1.Full)
    (h₂ : ∀ n, (Φ.app n).1.Faithful) (h₃ : ∀ n, Function.Surjective (Φ.app n).1.obj) :
    IsWeakEquivalence (spaceMap (C.comapTotal Φ)) := by
  refine Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun n => ?_
  let F : (C.comap Φ).Total n ⥤ C.Total n := ((C.comapTotal Φ).app n).1
  have : F.Full := ⟨fun {X Y} f => by
    obtain ⟨g, hg⟩ := (h₁ n).map_surjective f.1
    exact ⟨⟨g, (congrArg (C.push · X.cells) hg).trans f.2⟩, Subtype.ext hg⟩⟩
  have : F.Faithful := ⟨fun h => Subtype.ext ((h₂ n).map_injective (congrArg Subtype.val h))⟩
  have : F.EssSurj := ⟨fun ⟨X, c⟩ => by
    obtain ⟨Y, rfl⟩ := h₃ n X
    exact ⟨⟨Y, c⟩, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  exact isWeakEquivalence_nerveMap_of_isEquivalence F

end HigherFusion
