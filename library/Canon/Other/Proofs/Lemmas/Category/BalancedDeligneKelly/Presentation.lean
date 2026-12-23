import Canon.Other.Proofs.Lemmas.Category.AdjoinMorphisms
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# A small category presenting a balanced product

Given a bifunctor `B` out of module categories and small families of objects, we adjoin to a small
full subcategory of the target of `B` an invertible balancing at every triple from the families,
subject to naturality, the pentagon and the triangle identities. Functors out of the resulting
category are functors on the subcategory with such balancings.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v u₁ u₂ u₃ u₄ u

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [MonoidalLeftAction A N]
  {P₀ : Type u₄} [Category.{v} P₀]

variable (A M N P₀) in
/-- Small families of objects of the acting category, of the two factors and of the target. -/
structure BalancingFamilies where
  /-- The indices in `M`. -/
  ℳ : Type v
  /-- The indices in `A`. -/
  𝒜 : Type v
  /-- The indices in `N`. -/
  𝒩 : Type v
  /-- The indices in the target. -/
  ℬ : Type v
  /-- The objects of `M`. -/
  X : ℳ → M
  /-- The objects of `A`. -/
  Y : 𝒜 → A
  /-- The objects of `N`. -/
  Z : 𝒩 → N
  /-- The objects of the target. -/
  J : ℬ → P₀

namespace BalancingFamilies

variable (D : BalancingFamilies.{v} A M N P₀)

/-- The indices of the objects of `M` at which balancings are adjoined. -/
abbrev MIndex : Type v := D.ℳ ⊕ D.ℳ × D.𝒜

/-- The objects of `M` at which balancings are adjoined. -/
abbrev mObj : D.MIndex → M := Sum.elim D.X fun p ↦ D.X p.1 ⊙ᵣ D.Y p.2

/-- The indices of the objects of `A` at which balancings are adjoined. -/
abbrev AIndex : Type v := D.𝒜 ⊕ D.𝒜 × D.𝒜 ⊕ PUnit.{v + 1}

/-- The objects of `A` at which balancings are adjoined. -/
abbrev aObj : D.AIndex → A := Sum.elim D.Y (Sum.elim (fun p ↦ D.Y p.1 ⊗ D.Y p.2) fun _ ↦ 𝟙_ A)

/-- The indices of the objects of `N` at which balancings are adjoined. -/
abbrev NIndex : Type v := D.𝒩 ⊕ D.𝒜 × D.𝒩

/-- The objects of `N` at which balancings are adjoined. -/
abbrev nObj : D.NIndex → N := Sum.elim D.Z fun p ↦ D.Y p.1 ⊙ₗ D.Z p.2

/-- The triples at which balancings are adjoined. -/
abbrev Triple : Type v := D.MIndex × D.AIndex × D.NIndex

variable (B : M ⥤ N ⥤ P₀)

/-- The objects of the target which the balancings and their identities involve. -/
abbrev obj : D.ℬ ⊕ D.Triple ⊕ D.Triple ⊕ D.MIndex × D.NIndex → P₀ :=
  Sum.elim D.J (Sum.elim (fun t ↦ (B.obj (D.mObj t.1 ⊙ᵣ D.aObj t.2.1)).obj (D.nObj t.2.2))
    (Sum.elim (fun t ↦ (B.obj (D.mObj t.1)).obj (D.aObj t.2.1 ⊙ₗ D.nObj t.2.2))
      fun p ↦ (B.obj (D.mObj p.1)).obj (D.nObj p.2)))

/-- The small full subcategory of the target. -/
abbrev Base : Type v := InducedCategory P₀ (D.obj B)

/-- The source of the balancing at a triple. -/
abbrev src (t : D.Triple) : D.Base B := (Sum.inr (Sum.inl t) :)

/-- The target of the balancing at a triple. -/
abbrev tgt (t : D.Triple) : D.Base B := (Sum.inr (Sum.inr (Sum.inl t)) :)

/-- The object on a pair. -/
abbrev pair (p : D.MIndex × D.NIndex) : D.Base B := (Sum.inr (Sum.inr (Sum.inr p)) :)

/-- The category with a map in each direction adjoined at each triple. -/
abbrev Free : Type v :=
  Adjoin (Sum.elim (D.src B) (D.tgt B)) (Sum.elim (D.tgt B) (D.src B))

variable {D B}

/-- A morphism of the target between objects of the subcategory. -/
abbrev old {x y : D.Base B} (f : D.obj B x ⟶ D.obj B y) :
    (Adjoin.incl _ _).obj x ⟶ ((Adjoin.incl _ _).obj y : D.Free B) :=
  (Adjoin.incl _ _).map (InducedCategory.homMk f)

/-- The adjoined balancing. -/
abbrev fwd (t : D.Triple) :
    (Adjoin.incl _ _).obj (D.src B t) ⟶ ((Adjoin.incl _ _).obj (D.tgt B t) : D.Free B) :=
  Adjoin.new (Sum.elim (D.src B) (D.tgt B)) (Sum.elim (D.tgt B) (D.src B)) (.inl t)

/-- The adjoined inverse of the balancing. -/
abbrev bwd (t : D.Triple) :
    (Adjoin.incl _ _).obj (D.tgt B t) ⟶ ((Adjoin.incl _ _).obj (D.src B t) : D.Free B) :=
  Adjoin.new (Sum.elim (D.src B) (D.tgt B)) (Sum.elim (D.tgt B) (D.src B)) (.inr t)

variable (D B)

/-- The identities of a balancing: invertibility, naturality in the three variables, the pentagon
and the triangle. -/
inductive Rel : HomRel (D.Free B)
  | hom_inv (t : D.Triple) : Rel (fwd t ≫ bwd t) (𝟙 _)
  | inv_hom (t : D.Triple) : Rel (bwd t ≫ fwd t) (𝟙 _)
  | natural₁ {m m' : D.MIndex} (f : D.mObj m ⟶ D.mObj m') (a : D.AIndex) (n : D.NIndex) :
      Rel (old (x := D.src B (m, a, n)) (y := D.src B (m', a, n))
            ((B.map (f ⊵ᵣ D.aObj a)).app (D.nObj n)) ≫ fwd (m', a, n))
        (fwd (m, a, n) ≫ old (x := D.tgt B (m, a, n)) (y := D.tgt B (m', a, n))
            ((B.map f).app (D.aObj a ⊙ₗ D.nObj n)))
  | natural₂ (m : D.MIndex) {a a' : D.AIndex} (g : D.aObj a ⟶ D.aObj a') (n : D.NIndex) :
      Rel (old (x := D.src B (m, a, n)) (y := D.src B (m, a', n))
            ((B.map (D.mObj m ⊴ᵣ g)).app (D.nObj n)) ≫ fwd (m, a', n))
        (fwd (m, a, n) ≫ old (x := D.tgt B (m, a, n)) (y := D.tgt B (m, a', n))
            ((B.obj (D.mObj m)).map (g ⊵ₗ D.nObj n)))
  | natural₃ (m : D.MIndex) (a : D.AIndex) {n n' : D.NIndex} (h : D.nObj n ⟶ D.nObj n') :
      Rel (old (x := D.src B (m, a, n)) (y := D.src B (m, a, n'))
            ((B.obj (D.mObj m ⊙ᵣ D.aObj a)).map h) ≫ fwd (m, a, n'))
        (fwd (m, a, n) ≫ old (x := D.tgt B (m, a, n)) (y := D.tgt B (m, a, n'))
            ((B.obj (D.mObj m)).map (D.aObj a ⊴ₗ h)))
  | pentagon (x : D.ℳ) (y y' : D.𝒜) (z : D.𝒩) :
      Rel (fwd (.inl x, .inr (.inl (y, y')), .inl z) ≫
          old (x := D.tgt B (.inl x, .inr (.inl (y, y')), .inl z))
            (y := D.tgt B (.inl x, .inl y, .inr (y', z)))
            ((B.obj (D.X x)).map (αₗ (D.Y y) (D.Y y') (D.Z z)).hom))
        (old (x := D.src B (.inl x, .inr (.inl (y, y')), .inl z))
            (y := D.src B (.inr (x, y), .inl y', .inl z))
            ((B.map (αᵣ (D.X x) (D.Y y) (D.Y y')).hom).app (D.Z z)) ≫
          fwd (.inr (x, y), .inl y', .inl z) ≫
            old (x := D.tgt B (.inr (x, y), .inl y', .inl z))
              (y := D.src B (.inl x, .inl y, .inr (y', z))) (𝟙 _) ≫
              fwd (.inl x, .inl y, .inr (y', z)))
  | triangle (m : D.MIndex) (n : D.NIndex) :
      Rel (fwd (m, .inr (.inr PUnit.unit), n) ≫
          old (x := D.tgt B (m, .inr (.inr PUnit.unit), n)) (y := D.pair B (m, n))
            ((B.obj (D.mObj m)).map (λₗ (D.nObj n)).hom))
        (old (x := D.src B (m, .inr (.inr PUnit.unit), n)) (y := D.pair B (m, n))
            ((B.map (ρᵣ (D.mObj m)).hom).app (D.nObj n)))

/-- The presenting category. -/
abbrev Presented : Type v := CategoryTheory.Quotient (Rel D B)

/-- The functor from the subcategory to the presenting category. -/
abbrev incl : D.Base B ⥤ D.Presented B :=
  Adjoin.incl _ _ ⋙ CategoryTheory.Quotient.functor _

/-- The balancing in the presenting category. -/
def balanceIso (t : D.Triple) :
    (D.incl B).obj (D.src B t) ≅ (D.incl B).obj (D.tgt B t) where
  hom := (CategoryTheory.Quotient.functor _).map (fwd t)
  inv := (CategoryTheory.Quotient.functor _).map (bwd t)
  hom_inv_id := (Functor.map_comp _ _ _).symm.trans
    ((CategoryTheory.Quotient.sound _ (Rel.hom_inv t)).trans (Functor.map_id _ _))
  inv_hom_id := (Functor.map_comp _ _ _).symm.trans
    ((CategoryTheory.Quotient.sound _ (Rel.inv_hom t)).trans (Functor.map_id _ _))

variable {D B} {L : Type u} [Category.{v} L]

/-- The functor on the category with maps adjoined given by a functor on the subcategory with
balancings. -/
abbrev liftFree (F : D.Base B ⥤ L) (φ : ∀ t, F.obj (D.src B t) ≅ F.obj (D.tgt B t)) :
    D.Free B ⥤ L :=
  Adjoin.lift F fun i ↦ match i with
    | .inl t => (φ t).hom
    | .inr t => (φ t).inv

/-- The functor on the presenting category given by a functor on the subcategory with balancings
satisfying the identities. -/
def lift (F : D.Base B ⥤ L) (φ : ∀ t, F.obj (D.src B t) ≅ F.obj (D.tgt B t))
    (h : ∀ ⦃x y⦄ (f g : x ⟶ y), D.Rel B f g → (liftFree F φ).map f = (liftFree F φ).map g) :
    D.Presented B ⥤ L :=
  CategoryTheory.Quotient.lift _ (liftFree F φ) fun _ _ _ _ r ↦ h _ _ r

/-- The lift restricts to the functor. -/
def inclCompLiftIso (F : D.Base B ⥤ L) (φ : ∀ t, F.obj (D.src B t) ≅ F.obj (D.tgt B t))
    (h : ∀ ⦃x y⦄ (f g : x ⟶ y), D.Rel B f g → (liftFree F φ).map f = (liftFree F φ).map g) :
    D.incl B ⋙ lift F φ h ≅ F :=
  Adjoin.inclCompLiftIso F _

/-- A family of maps is natural on the presenting category as soon as it is natural on the
subcategory and for the balancings. -/
theorem naturality_of_generators {G G' : D.Presented B ⥤ L}
    (τ : ∀ x, G.obj ((D.incl B).obj x) ⟶ G'.obj ((D.incl B).obj x))
    (h₁ : ∀ {x y : D.Base B} (f : x ⟶ y),
      G.map ((D.incl B).map f) ≫ τ y = τ x ≫ G'.map ((D.incl B).map f))
    (h₂ : ∀ t, G.map (D.balanceIso B t).hom ≫ τ (D.tgt B t) =
      τ (D.src B t) ≫ G'.map (D.balanceIso B t).hom)
    {x y : D.Presented B} (f : x ⟶ y) :
    G.map f ≫ τ y.as.as.as = τ x.as.as.as ≫ G'.map f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  refine Adjoin.naturality_of_generators (G := CategoryTheory.Quotient.functor _ ⋙ G)
    (G' := CategoryTheory.Quotient.functor _ ⋙ G') τ h₁ (fun i ↦ ?_) g
  match i with
  | .inl t => exact h₂ t
  | .inr t =>
    change G.map (D.balanceIso B t).inv ≫ τ (D.src B t) =
      τ (D.tgt B t) ≫ G'.map (D.balanceIso B t).inv
    rw [← cancel_epi (G.map (D.balanceIso B t).hom), ← Category.assoc, ← G.map_comp,
      ← Category.assoc, h₂ t, Category.assoc, ← G'.map_comp]
    simp

end BalancingFamilies

end Canon
