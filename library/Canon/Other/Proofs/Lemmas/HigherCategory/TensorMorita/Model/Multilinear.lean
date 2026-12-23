import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension

/-!
# Transformations with a parameter out of a relative tensor product

Transformations between families of right exact linear functors out of a relative tensor product
are determined on the products of objects, and a family there which is natural in the parameter
extends to one. Applied one variable after another this prescribes associators of iterated
relative tensor products and proves equations between them.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {R : Type u₄} [Category.{v₄} R]
  {B : BalancedFunctor k C M N P} (hB : B.IsRelativeTensor)

namespace BalancedFunctor.IsRelativeTensor

include hB

/-- A family on the products of objects, natural in all three variables and commuting with the
balancing, extends to a transformation of families of functors out of a relative tensor
product. -/
theorem exists_familyTrans {Φ Ψ : R ⥤ P ⥤ L} (hΦ : ∀ r, IsRightExactLinear k (Φ.obj r))
    (hΨ : ∀ r, IsRightExactLinear k (Ψ.obj r))
    (φ : ∀ r m n, (Φ.obj r).obj ((B.toFunctor.obj m).obj n) ⟶
      (Ψ.obj r).obj ((B.toFunctor.obj m).obj n))
    (h₀ : ∀ {r r' : R} (u : r ⟶ r') m n, (Φ.map u).app _ ≫ φ r' m n = φ r m n ≫ (Ψ.map u).app _)
    (h₁ : ∀ r {m m' : M} (f : m ⟶ m') (n : N),
      (Φ.obj r).map ((B.toFunctor.map f).app n) ≫ φ r m' n =
        φ r m n ≫ (Ψ.obj r).map ((B.toFunctor.map f).app n))
    (h₂ : ∀ r (m : M) {n n' : N} (g : n ⟶ n'),
      (Φ.obj r).map ((B.toFunctor.obj m).map g) ≫ φ r m n' =
        φ r m n ≫ (Ψ.obj r).map ((B.toFunctor.obj m).map g))
    (h₃ : ∀ r m c n, (Φ.obj r).map (B.balance m c n).hom ≫ φ r m (c ⊙ₗ n) =
      φ r (m ⊙ᵣ c) n ≫ (Ψ.obj r).map (B.balance m c n).hom) :
    ∃ α : Φ ⟶ Ψ, ∀ r m n, (α.app r).app ((B.toFunctor.obj m).obj n) = φ r m n := by
  choose α hα using fun r ↦
    hB.exists_natTrans (hΦ r) (hΨ r) (φ r) (h₁ r) (h₂ r) (h₃ r)
  exact ⟨{ app := α
           naturality := fun r r' u ↦ hB.natTrans_ext (hΦ r) (hΨ r') fun m n ↦ by
             simp only [NatTrans.comp_app, hα]
             exact h₀ u m n }, hα⟩

/-- The same for families of isomorphisms. -/
theorem exists_familyIso {Φ Ψ : R ⥤ P ⥤ L} (hΦ : ∀ r, IsRightExactLinear k (Φ.obj r))
    (hΨ : ∀ r, IsRightExactLinear k (Ψ.obj r))
    (φ : ∀ r m n, (Φ.obj r).obj ((B.toFunctor.obj m).obj n) ≅
      (Ψ.obj r).obj ((B.toFunctor.obj m).obj n))
    (h₀ : ∀ {r r' : R} (u : r ⟶ r') m n,
      (Φ.map u).app _ ≫ (φ r' m n).hom = (φ r m n).hom ≫ (Ψ.map u).app _)
    (h₁ : ∀ r {m m' : M} (f : m ⟶ m') (n : N),
      (Φ.obj r).map ((B.toFunctor.map f).app n) ≫ (φ r m' n).hom =
        (φ r m n).hom ≫ (Ψ.obj r).map ((B.toFunctor.map f).app n))
    (h₂ : ∀ r (m : M) {n n' : N} (g : n ⟶ n'),
      (Φ.obj r).map ((B.toFunctor.obj m).map g) ≫ (φ r m n').hom =
        (φ r m n).hom ≫ (Ψ.obj r).map ((B.toFunctor.obj m).map g))
    (h₃ : ∀ r m c n, (Φ.obj r).map (B.balance m c n).hom ≫ (φ r m (c ⊙ₗ n)).hom =
      (φ r (m ⊙ᵣ c) n).hom ≫ (Ψ.obj r).map (B.balance m c n).hom) :
    ∃ α : Φ ≅ Ψ, ∀ r m n, (α.hom.app r).app ((B.toFunctor.obj m).obj n) = (φ r m n).hom := by
  obtain ⟨α, hα⟩ := hB.exists_familyTrans hΦ hΨ (fun r m n ↦ (φ r m n).hom) h₀ h₁ h₂ h₃
  have : ∀ r, IsIso (α.app r) := fun r ↦ by
    obtain ⟨e, he⟩ := hB.exists_natIso (hΦ r) (hΨ r) (fun m n ↦ (φ r m n).hom) (h₁ r) (h₂ r)
      (h₃ r) fun m n ↦ Iso.isIso_hom _
    rw [hB.natTrans_ext (hΦ r) (hΨ r) (α := α.app r) (β := e.hom) fun m n ↦
      (hα r m n).trans (he m n).symm]
    infer_instance
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨asIso α, hα⟩

/-- Transformations of functors out of a relative tensor product and a parameter, the product
first, agree as soon as they agree on the products of objects. -/
theorem bifunctorTrans_ext {Φ Ψ : P ⥤ R ⥤ L} (hΦ : ∀ r, IsRightExactLinear k (Φ.flip.obj r))
    (hΨ : ∀ r, IsRightExactLinear k (Ψ.flip.obj r)) {α β : Φ ⟶ Ψ}
    (h : ∀ m n r, (α.app ((B.toFunctor.obj m).obj n)).app r =
      (β.app ((B.toFunctor.obj m).obj n)).app r) : α = β := by
  refine NatTrans.ext (funext fun p ↦ NatTrans.ext (funext fun r ↦ ?_))
  exact hB.hom_ext (hΦ r) (hΨ r) (fun p ↦ (α.app p).app r) (fun p ↦ (β.app p).app r)
    (fun u ↦ congr_app (α.naturality u) r) (fun u ↦ congr_app (β.naturality u) r)
    (fun m n ↦ h m n r) p

/-- A family on the products of objects and a parameter, natural in all three variables and
commuting with the balancing, extends to a transformation of functors of two variables. -/
theorem exists_bifunctorTrans {Φ Ψ : P ⥤ R ⥤ L} (hΦ : ∀ r, IsRightExactLinear k (Φ.flip.obj r))
    (hΨ : ∀ r, IsRightExactLinear k (Ψ.flip.obj r))
    (φ : ∀ m n r, (Φ.obj ((B.toFunctor.obj m).obj n)).obj r ⟶
      (Ψ.obj ((B.toFunctor.obj m).obj n)).obj r)
    (h₀ : ∀ m n {r r' : R} (u : r ⟶ r'), (Φ.obj _).map u ≫ φ m n r' = φ m n r ≫ (Ψ.obj _).map u)
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) r,
      (Φ.map ((B.toFunctor.map f).app n)).app r ≫ φ m' n r =
        φ m n r ≫ (Ψ.map ((B.toFunctor.map f).app n)).app r)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') r,
      (Φ.map ((B.toFunctor.obj m).map g)).app r ≫ φ m n' r =
        φ m n r ≫ (Ψ.map ((B.toFunctor.obj m).map g)).app r)
    (h₃ : ∀ m c n r, (Φ.map (B.balance m c n).hom).app r ≫ φ m (c ⊙ₗ n) r =
      φ (m ⊙ᵣ c) n r ≫ (Ψ.map (B.balance m c n).hom).app r) :
    ∃ α : Φ ⟶ Ψ, ∀ m n r, (α.app ((B.toFunctor.obj m).obj n)).app r = φ m n r := by
  obtain ⟨α, hα⟩ := hB.exists_familyTrans (Φ := Φ.flip) (Ψ := Ψ.flip) hΦ hΨ
    (fun r m n ↦ φ m n r) (fun u m n ↦ h₀ m n u) (fun r _ _ f n ↦ h₁ f n r)
    (fun r m _ _ g ↦ h₂ m g r) (fun r m c n ↦ h₃ m c n r)
  exact ⟨{ app := fun p ↦ { app := fun r ↦ (α.app r).app p
                            naturality := fun r r' u ↦ congr_app (α.naturality u) p }
           naturality := fun p p' u ↦ NatTrans.ext (funext fun r ↦ (α.app r).naturality u) },
    fun m n r ↦ hα r m n⟩

end BalancedFunctor.IsRelativeTensor

end Canon
