import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeTensorLift

/-!
# Functors out of a relative tensor product

A relative tensor product `P` of `M` and `N` is handled through its universal property: natural
transformations between right exact linear functors out of `P` are determined by, and can be
prescribed on, the products of objects, and a balanced functor extends to a right exact linear
functor on `P`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {B : BalancedFunctor k C M N P} (hB : B.IsRelativeTensor)

namespace BalancedFunctor.IsRelativeTensor

include hB

/-- Natural transformations of right exact linear functors out of a relative tensor product agree
as soon as they agree on the products of objects. -/
theorem natTrans_ext {F G : P ⥤ L} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
    {α β : F ⟶ G} (h : ∀ m n, α.app ((B.toFunctor.obj m).obj n) =
      β.app ((B.toFunctor.obj m).obj n)) : α = β := by
  have := hB.postcomp_isEquivalence L
  let a : (⟨F, hF⟩ : RightExactLinearFunctor k P L) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk α
  let b : (⟨F, hF⟩ : RightExactLinearFunctor k P L) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk β
  have hab : a = b := (B.postcomp L).map_injective (by ext m n; exact h m n)
  exact congrArg (fun t => t.hom) hab

/-- Natural families on a relative tensor product agree as soon as they agree on the products of
objects. -/
theorem hom_ext {F G : P ⥤ L} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
    (f g : ∀ p, F.obj p ⟶ G.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), F.map u ≫ f p' = f p ≫ G.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), F.map u ≫ g p' = g p ≫ G.map u)
    (h : ∀ m n, f ((B.toFunctor.obj m).obj n) = g ((B.toFunctor.obj m).obj n)) (p : P) :
    f p = g p :=
  congr_app (hB.natTrans_ext hF hG (α := { app := f, naturality := fun _ _ u => hf u })
    (β := { app := g, naturality := fun _ _ u => hg u }) h) p

variable {F G : P ⥤ L} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
  (φ : ∀ m n, F.obj ((B.toFunctor.obj m).obj n) ⟶ G.obj ((B.toFunctor.obj m).obj n))
  (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), F.map ((B.toFunctor.map f).app n) ≫ φ m' n =
    φ m n ≫ G.map ((B.toFunctor.map f).app n))
  (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), F.map ((B.toFunctor.obj m).map g) ≫ φ m n' =
    φ m n ≫ G.map ((B.toFunctor.obj m).map g))
  (h₃ : ∀ m c n, F.map (B.balance m c n).hom ≫ φ m (c ⊙ₗ n) =
    φ (m ⊙ᵣ c) n ≫ G.map (B.balance m c n).hom)

include hF hG h₁ h₂ h₃

/-- A natural family on the products of objects that commutes with the balancing extends to a
natural transformation of right exact linear functors out of a relative tensor product. -/
theorem exists_natTrans :
    ∃ α : F ⟶ G, ∀ m n, α.app ((B.toFunctor.obj m).obj n) = φ m n := by
  have := hB.postcomp_isEquivalence L
  let t : (B.postcomp L).obj ⟨F, hF⟩ ⟶ (B.postcomp L).obj ⟨G, hG⟩ :=
    { toNatTrans :=
        { app := fun m => { app := φ m, naturality := fun _ _ g => h₂ m g }
          naturality := fun _ _ f => NatTrans.ext (funext fun n => h₁ f n) }
      comm := h₃ }
  refine ⟨((B.postcomp L).preimage t).hom, fun m n => ?_⟩
  exact congrArg (fun s => (BalancedTransformation.toNatTrans s).app m |>.app n)
    ((B.postcomp L).map_preimage t)

/-- A natural family of isomorphisms on the products of objects that commutes with the balancing
extends to a natural isomorphism of right exact linear functors out of a relative tensor
product. -/
theorem exists_natIso (hφ : ∀ m n, IsIso (φ m n)) :
    ∃ α : F ≅ G, ∀ m n, α.hom.app ((B.toFunctor.obj m).obj n) = φ m n := by
  obtain ⟨α, hα⟩ := hB.exists_natTrans hF hG φ h₁ h₂ h₃
  obtain ⟨β, hβ⟩ := hB.exists_natTrans hG hF (fun m n => inv (φ m n))
    (fun {m m'} f n => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₁ f n).symm)
    (fun m {n n'} g => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₂ m g).symm)
    (fun m c n => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₃ m c n).symm)
  refine ⟨⟨α, β, hB.natTrans_ext hF hF fun m n => ?_, hB.natTrans_ext hG hG fun m n => ?_⟩, hα⟩
  · simp [hα, hβ]
  · simp [hα, hβ]

end BalancedFunctor.IsRelativeTensor

/-- The right exact linear extension of a balanced functor to a relative tensor product. -/
noncomputable def BalancedFunctor.IsRelativeTensor.lift (hB : B.IsRelativeTensor)
    (F : BalancedFunctor k C M N L) : RightExactLinearFunctor k P L :=
  letI := hB.postcomp_isEquivalence L
  (B.postcomp L).objPreimage F

/-- The extension of a balanced functor restricts to it on the products of objects. -/
noncomputable def BalancedFunctor.IsRelativeTensor.liftIso (hB : B.IsRelativeTensor)
    (F : BalancedFunctor k C M N L) : B.postcompObj (hB.lift F) ≅ F :=
  letI := hB.postcomp_isEquivalence L
  (B.postcomp L).objObjPreimageIso F

end Canon
