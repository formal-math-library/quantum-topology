import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# The collage of a functor

The collage of `q : C ⥤ B` has the objects of `C` and of `B`, with the arrows of both and, from
`c` to `b`, the arrows `q c ⟶ b`. A functor out of it is a pair of functors with a natural
transformation along `q`.

## Main definitions

* `Canon.FunctorCollage`, `Canon.FunctorCollage.inclLeft`, `Canon.FunctorCollage.inclRight`
* `Canon.FunctorCollage.unit`, `Canon.FunctorCollage.desc`, `Canon.FunctorCollage.map`
* `Canon.FunctorCollage.vertical`: the arrows of a class in `C` and the identities `q c ⟶ q c`
-/

open CategoryTheory

namespace Canon

universe v v' u u'

variable {C : Type u} [Category.{v} C] {B : Type u'} [Category.{v} B]

/-- The objects of the collage of a functor: those of its source and those of its target. -/
inductive FunctorCollage (q : C ⥤ B) : Type max u u'
  /-- An object of the source. -/
  | left (c : C)
  /-- An object of the target. -/
  | right (b : B)

namespace FunctorCollage

variable {q : C ⥤ B}

/-- The arrows of the collage. -/
def Hom : FunctorCollage q → FunctorCollage q → Type v
  | .left c, .left c' => c ⟶ c'
  | .left c, .right b => q.obj c ⟶ b
  | .right _, .left _ => PEmpty
  | .right b, .right b' => b ⟶ b'

/-- The identity of an object of the collage. -/
def id : ∀ X : FunctorCollage q, Hom X X
  | .left c => 𝟙 c
  | .right b => 𝟙 b

/-- The composite of two arrows of the collage. -/
def comp : ∀ {X Y Z : FunctorCollage q}, Hom X Y → Hom Y Z → Hom X Z
  | .left _, .left _, .left _, f, g => (f ≫ g : _ ⟶ _)
  | .left _, .left _, .right _, f, g => (q.map f ≫ g : _ ⟶ _)
  | .left _, .right _, .right _, f, g => (f ≫ g : _ ⟶ _)
  | .right _, .right _, .right _, f, g => (f ≫ g : _ ⟶ _)
  | _, .right _, .left _, _, g => g.elim
  | .right _, .left _, _, f, _ => f.elim

instance category : Category.{v} (FunctorCollage q) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro (c | b) (c' | b') f
    exacts [Category.id_comp (f : c ⟶ c'), (congrArg (· ≫ (f : q.obj c ⟶ b')) (q.map_id c)).trans
        (Category.id_comp _), f.elim,
      Category.id_comp (f : b ⟶ b')]
  comp_id := by
    rintro (c | b) (c' | b') f
    exacts [Category.comp_id (f : c ⟶ c'), Category.comp_id (f : q.obj c ⟶ b'), f.elim,
      Category.comp_id (f : b ⟶ b')]
  assoc := by
    rintro (c | b) (c' | b') (c'' | b'') (d | d) f g h <;>
      first
        | exact f.elim
        | exact g.elim
        | exact h.elim
        | exact Category.assoc (f : _ ⟶ _) g h
        | exact ((congrArg (· ≫ (h : _ ⟶ _)) (q.map_comp f g)).trans (Category.assoc _ _ _) : _)
        | exact Category.assoc (q.map f) g h

variable (q) in
/-- The source of the functor, in its collage. -/
def inclLeft : C ⥤ FunctorCollage q where
  obj := .left
  map f := f

variable (q) in
/-- The target of the functor, in its collage. -/
def inclRight : B ⥤ FunctorCollage q where
  obj := .right
  map f := f

variable (q) in
/-- The arrows from the objects of the source to their images. -/
def unit : inclLeft q ⟶ q ⋙ inclRight q where
  app c := 𝟙 (q.obj c)
  naturality _ _ u := (Category.comp_id (q.map u)).trans (Category.id_comp (q.map u)).symm

theorem unit_comp {c : C} {b : B} (f : q.obj c ⟶ b) :
    (unit q).app c ≫ (inclRight q).map f = (f : (.left c : FunctorCollage q) ⟶ .right b) :=
  Category.id_comp f

instance : (inclLeft q).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩

instance : (inclLeft q).Faithful := ⟨fun h ↦ h⟩

instance : (inclRight q).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩

instance : (inclRight q).Faithful := ⟨fun h ↦ h⟩

theorem injective_inclLeft_obj : Function.Injective (inclLeft q).obj :=
  fun _ _ h ↦ FunctorCollage.left.inj h

theorem injective_inclRight_obj : Function.Injective (inclRight q).obj :=
  fun _ _ h ↦ FunctorCollage.right.inj h

theorem right_notMem_range_inclLeft (b : B) :
    FunctorCollage.right b ∉ Set.range (inclLeft q).obj :=
  fun ⟨c, h⟩ ↦ by simp [inclLeft] at h

theorem exists_eq_right {d : FunctorCollage q} (hd : d ∉ Set.range (inclLeft q).obj) :
    ∃ b, d = .right b := by
  cases d with
  | left c => exact absurd ⟨c, rfl⟩ hd
  | right b => exact ⟨b, rfl⟩

section desc

variable {I : Type*} [Category I] (GC : C ⥤ I) (GB : B ⥤ I) (τ : GC ⟶ q ⋙ GB)

/-- A functor out of the collage from functors out of both sides and a natural transformation
along `q`. -/
def desc : FunctorCollage q ⥤ I where
  obj
    | .left c => GC.obj c
    | .right b => GB.obj b
  map {X Y} f :=
    match X, Y, f with
    | .left _, .left _, f => GC.map f
    | .left c, .right _, f => τ.app c ≫ GB.map f
    | .right _, .left _, f => f.elim
    | .right _, .right _, f => GB.map f
  map_id := by
    rintro (c | b)
    exacts [GC.map_id c, GB.map_id b]
  map_comp := by
    rintro (c | b) (c' | b') (c'' | b'') f g <;>
      first
        | exact f.elim
        | exact g.elim
        | exact GC.map_comp f g
        | exact GB.map_comp f g
        | exact (congrArg (τ.app c ≫ ·) (GB.map_comp f g)).trans (Category.assoc _ _ _).symm
        | exact ((congrArg (τ.app c ≫ ·) (GB.map_comp (q.map f) g)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ GB.map g) (τ.naturality f).symm))).trans
            (Category.assoc _ _ _)

theorem inclLeft_desc : inclLeft q ⋙ desc GC GB τ = GC := rfl

theorem inclRight_desc : inclRight q ⋙ desc GC GB τ = GB := rfl

/-- Two functors out of the collage agree if they agree on both sides and on the arrows from each
object to its image. -/
theorem hext {H H' : FunctorCollage q ⥤ I} (hl : inclLeft q ⋙ H = inclLeft q ⋙ H')
    (hr : inclRight q ⋙ H = inclRight q ⋙ H')
    (hu : ∀ c, HEq (H.map ((unit q).app c)) (H'.map ((unit q).app c))) : H = H' := by
  have ho : ∀ X, H.obj X = H'.obj X := by
    rintro (c | b)
    exacts [Functor.congr_obj hl c, Functor.congr_obj hr b]
  refine CategoryTheory.Functor.ext ho ?_
  rintro (c | b) (c' | b') f
  · exact Functor.congr_hom hl f
  · have hf : ∀ K : FunctorCollage q ⥤ I, K.map (X := .left c) (Y := .right b') f =
        K.map ((unit q).app c) ≫ (inclRight q ⋙ K).map f := fun K ↦
      (congrArg K.map (unit_comp (f : q.obj c ⟶ b')).symm).trans (K.map_comp _ _)
    have key : ∀ {x y z x' y' z' : I} (φ : x ⟶ y) (ψ : y ⟶ z) (φ' : x' ⟶ y') (ψ' : y' ⟶ z'),
        x = x' → y = y' → z = z' → HEq φ φ' → HEq ψ ψ' → HEq (φ ≫ ψ) (φ' ≫ ψ') := by
      rintro x y z _ _ _ φ ψ φ' ψ' rfl rfl rfl ⟨⟩ ⟨⟩
      rfl
    refine (conj_eqToHom_iff_heq _ _ (ho _) (ho _)).2 ?_
    refine (heq_of_eq (hf H)).trans ((key _ _ _ _ (ho _) (ho _) (ho _) (hu c) ?_).trans
      (heq_of_eq (hf H').symm))
    exact (conj_eqToHom_iff_heq _ _ (ho _) (ho _)).1 (Functor.congr_hom hr f)
  · exact f.elim
  · exact Functor.congr_hom hr f

end desc

section map

variable {C' : Type u} [Category.{v} C'] {B' : Type u'} [Category.{v} B'] {q' : C' ⥤ B'}

variable (q') in
/-- The map of collages given by a strictly commutative square. -/
def map (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) : FunctorCollage q ⥤ FunctorCollage q' :=
  desc (f ⋙ inclLeft q') (g ⋙ inclRight q')
    { app := fun c ↦ (eqToHom (Functor.congr_obj h c) : q'.obj (f.obj c) ⟶ g.obj (q.obj c))
      naturality := fun c c' u ↦ by
        show q'.map (f.map u) ≫ eqToHom _ = eqToHom _ ≫ g.map (q.map u)
        rw [← Functor.comp_map, Functor.congr_hom h u]
        simp }

theorem inclLeft_map (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) :
    inclLeft q ⋙ map q' f g h = f ⋙ inclLeft q' := rfl

theorem inclRight_map (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) :
    inclRight q ⋙ map q' f g h = g ⋙ inclRight q' := rfl

theorem map_id (h : 𝟭 C ⋙ q = q ⋙ 𝟭 B) : map q (𝟭 C) (𝟭 B) h = 𝟭 (FunctorCollage q) := by
  refine hext rfl rfl fun c ↦ heq_of_eq ?_
  exact Category.comp_id (𝟙 (q.obj c))

theorem map_map {C'' : Type u} [Category.{v} C''] {B'' : Type u'} [Category.{v} B'']
    {q'' : C'' ⥤ B''} (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) (f' : C' ⥤ C'')
    (g' : B' ⥤ B'') (h' : f' ⋙ q'' = q' ⋙ g') (h'' : (f ⋙ f') ⋙ q'' = q ⋙ g ⋙ g') :
    map q' f g h ⋙ map q'' f' g' h' = map q'' (f ⋙ f') (g ⋙ g') h'' := by
  refine hext rfl rfl fun c ↦ heq_of_eq ?_
  show eqToHom (Functor.congr_obj h' (f.obj c)) ≫
      g'.map (eqToHom (Functor.congr_obj h c) ≫ g.map (𝟙 (q.obj c))) =
    eqToHom (Functor.congr_obj h'' c) ≫ (g ⋙ g').map (𝟙 (q.obj c))
  simp [eqToHom_map]

end map

/-- The arrows of a class in the source and the identities from each object to its image. -/
def vertical (q : C ⥤ B) (W : MorphismProperty C) : MorphismProperty (FunctorCollage q) :=
  fun {X Y} f ↦
    match X, Y, f with
    | .left _, .left _, f => W f
    | .left c, .right b, f => ∃ h : q.obj c = b, f = eqToHom h
    | .right _, _, _ => False

theorem exists_eq_left_of_vertical {W : MorphismProperty C} {X Y : FunctorCollage q} (f : X ⟶ Y)
    (hf : vertical q W f) : X ∈ Set.range (inclLeft q).obj := by
  cases X with
  | left c => exact ⟨c, rfl⟩
  | right b => cases Y <;> exact False.elim hf

end FunctorCollage

end Canon
