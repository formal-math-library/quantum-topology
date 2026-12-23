import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Category.GaloisConnection

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DerivedSumModels

open CategoryTheory Functor Limits

section Kan

variable {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} H] {i : D ⥤ C} {L : C ⥤ D} (adj : i ⊣ L) (F : C ⥤ H)

/-- The counit `L ⋙ (i ⋙ F) ⟶ F` of the right Kan extension along a right adjoint: `F` applied
to the counit of the adjunction. -/
def kanCounit : L ⋙ (i ⋙ F) ⟶ F := whiskerRight adj.counit F

/-- The lift into `i ⋙ F` of a right extension `β : L ⋙ G ⟶ F`: `G.map η ≫ β_i`. -/
def kanLift {G : D ⥤ H} (β : L ⋙ G ⟶ F) : G ⟶ i ⋙ F where
  app Y := G.map (adj.unit.app Y) ≫ β.app (i.obj Y)
  naturality Y Y' f := by
    have h := β.naturality (i.map f)
    dsimp at h ⊢
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp]
    congr 2
    exact adj.unit.naturality f

/-- The lift factors `β` through the counit. -/
theorem kanLift_fac {G : D ⥤ H} (β : L ⋙ G ⟶ F) :
    whiskerLeft L (kanLift adj F β) ≫ kanCounit adj F = β := by
  ext X
  have h := β.naturality (adj.counit.app X)
  dsimp [kanLift, kanCounit] at h ⊢
  rw [Category.assoc, ← h, ← Category.assoc, ← G.map_comp, Adjunction.right_triangle_components,
    G.map_id, Category.id_comp]

/-- Any map into `i ⋙ F` that factors `β` through the counit is the lift. -/
theorem kanLift_unique {G : D ⥤ H} (β : L ⋙ G ⟶ F) (δ : G ⟶ i ⋙ F)
    (hδ : whiskerLeft L δ ≫ kanCounit adj F = β) : δ = kanLift adj F β := by
  ext Y
  have h := congrArg (fun τ => τ.app (i.obj Y)) hδ
  have n := δ.naturality (adj.unit.app Y)
  dsimp [kanLift, kanCounit] at h n ⊢
  rw [← h, ← Category.assoc, n, Category.assoc, ← F.map_comp,
    Adjunction.left_triangle_components, F.map_id, Category.comp_id]

/-- Along a right adjoint `L` with left adjoint `i`, `i ⋙ F` with counit `F ∘ ε` is a right Kan
extension of `F`. -/
theorem isRightKanExtension_of_adjunction : (i ⋙ F).IsRightKanExtension (kanCounit adj F) :=
  ⟨⟨IsTerminal.ofUniqueHom
    (fun E => CostructuredArrow.homMk (kanLift adj F E.hom) (kanLift_fac adj F E.hom))
    (fun E m => CostructuredArrow.hom_ext _ _
      (kanLift_unique adj F E.hom m.left (CostructuredArrow.w m)))⟩⟩

end Kan

section Sum

/-- `n ↦ 2n` and `c ↦ c / 2` form a Galois connection on `ℕ`: `2n ≤ c ↔ n ≤ c / 2`. -/
theorem double_half_gc : GaloisConnection (fun n : ℕ => 2 * n) (fun c : ℕ => c / 2) :=
  fun n c => by
    show 2 * n ≤ c ↔ n ≤ c / 2
    omega

/-- The inclusion of the ⸢cofibrant⸣ (even) numbers, `n ↦ 2n`, as a functor of posets. -/
def double : ℕ ⥤ ℕ := double_half_gc.monotone_l.functor

/-- The class of a number, `c ↦ c / 2`, as a functor of posets. -/
def half : ℕ ⥤ ℕ := double_half_gc.monotone_u.functor

/-- `double ⊣ half`. -/
def doubleHalfAdj : double ⊣ half := double_half_gc.adjunction

/-- `double` is full: `2n ≤ 2n'` gives `n ≤ n'`. -/
theorem double_full : double.Full :=
  ⟨fun {n n'} f => ⟨homOfLE (by have := leOfHom f; change 2 * n ≤ 2 * n' at this; omega),
    Subsingleton.elim _ _⟩⟩

/-- `double` is faithful (the poset `ℕ` is thin). -/
theorem double_faithful : double.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

/-- The weak equivalences: the maps `c ≤ c'` with `c / 2 = c' / 2`, those inverted by `half`. -/
abbrev halfW : MorphismProperty ℕ := (MorphismProperty.isomorphisms ℕ).inverseImage half

/-- `half` is the localization of `ℕ` at `halfW`. -/
theorem half_isLocalization : half.IsLocalization halfW := by
  have := double_full
  have := double_faithful
  exact doubleHalfAdj.isLocalization'

/-- Addition on the poset `ℕ`, as a functor of two variables. -/
def addFunctor : ℕ ⥤ ℕ ⥤ ℕ where
  obj a :=
    { obj := fun b => a + b
      map := fun f => homOfLE (Nat.add_le_add_left (leOfHom f) a) }
  map f := { app := fun b => homOfLE (Nat.add_le_add_right (leOfHom f) b) }

/-- `double × double ⊣ half × half`. -/
def doubleHalfAdjProd : double.prod double ⊣ half.prod half :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => (doubleHalfAdj.homEquiv _ _ f.1, doubleHalfAdj.homEquiv _ _ f.2)
          invFun := fun g =>
            ((doubleHalfAdj.homEquiv _ _).symm g.1, (doubleHalfAdj.homEquiv _ _).symm g.2)
          left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm := fun _ _ =>
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ =>
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

end Sum

end DerivedSumModels
