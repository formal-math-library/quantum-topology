/-
Transformations of functors of three variables on a relative Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.InducedTransformationExistence

/-!
# Transformations of functors on a relative Deligne tensor product

Let `T : M × N → P`, written `(m, n) ↦ m ⊠ n`, exhibit `P` as the relative Deligne tensor product of
`M` and `N` over `B`, and assume that every object of `P` is a quotient of an object `m ⊠ n`.

* `TensorCat.IsRelativeDeligneProduct.naturality_of_balanced`: a family of morphisms at the objects
  `m ⊠ n` between two right exact functors that is natural in `m` and `n` and compatible with the
  balancing is natural for all morphisms of `P`.
* `TensorCat.IsRelativeDeligneProduct.exists_natIso₃`: such families of isomorphisms in three
  variables are the components of a natural isomorphism.
-/

namespace TensorCat.IsRelativeDeligneProduct

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)
  (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)

include hT hL

/-- A family of morphisms at the objects `m ⊠ n` that is natural in `m` and `n` and compatible with
the balancing is natural for all morphisms between these objects. -/
theorem naturality_of_balanced {H H' : P ⥤ L} (hH : IsRightExactLinear k H)
    (hH' : IsRightExactLinear k H')
    (θ : ∀ X : M × N, H.obj ((Functor.uncurry.obj T.functor).obj X) ⟶
      H'.obj ((Functor.uncurry.obj T.functor).obj X))
    (hθ : ∀ {X X' : M × N} (f : X ⟶ X'),
      H.map ((Functor.uncurry.obj T.functor).map f) ≫ θ X' =
        θ X ≫ H'.map ((Functor.uncurry.obj T.functor).map f))
    (hbal : ∀ (m : M) (b : B) (n : N),
      H.map (T.balancing m b n).hom ≫ θ (m, b ⊙ₗ n) =
        θ (m ⊙ᵣ b, n) ≫ H'.map (T.balancing m b n).hom)
    {X X' : M × N} (f : (Functor.uncurry.obj T.functor).obj X ⟶
      (Functor.uncurry.obj T.functor).obj X') :
    H.map f ≫ θ X' = θ X ≫ H'.map f := by
  obtain ⟨φ, hφ⟩ := hT.exists_natTrans hL hH hH' (fun m n => θ (m, n))
    (fun {m m' n n'} f g => hθ (X := (m, n)) (X' := (m', n')) (Prod.mkHom f g)) hbal
  have h := φ.naturality f
  rwa [show φ.app ((Functor.uncurry.obj T.functor).obj X) = θ X from hφ X.1 X.2,
    show φ.app ((Functor.uncurry.obj T.functor).obj X') = θ X' from hφ X'.1 X'.2] at h

omit hL in
/-- The objects `m ⊠ n` with all morphisms of `P` between them are dense in `P`. -/
theorem isRexDense_inducedFunctor
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π) :
    IsRexDense k (inducedFunctor (Functor.uncurry.obj T.functor).obj) := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨m, n, π, hπ⟩ := hgen p
    exact ⟨(m, n), π, hπ⟩
  · obtain ⟨γ, hγ⟩ := hT.exists_natTrans ⟨inferInstance, rfl⟩ hF hG (fun m n => τ.app (m, n))
      (fun {m m' n n'} f g => τ.naturality (X := (m, n)) (Y := (m', n'))
        (InducedCategory.homMk ((Functor.uncurry.obj T.functor).map (Prod.mkHom f g))))
      (fun m b n => τ.naturality (X := (m ⊙ᵣ b, n)) (Y := (m, b ⊙ₗ n))
        (InducedCategory.homMk (T.balancing m b n).hom))
    exact ⟨γ, fun X => hγ X.1 X.2⟩

/-- Isomorphisms between the values at the triples of objects `m ⊠ n` of two functors of three
variables that are right exact in each variable, natural and compatible with the balancing in each
variable, are the components of a natural isomorphism. -/
theorem exists_natIso₃
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π)
    {F G : P ⥤ P ⥤ P ⥤ L} (hF : IsRightExactTrilinear k F) (hG : IsRightExactTrilinear k G)
    (θ : ∀ X Y Z : M × N, ((F.obj ((Functor.uncurry.obj T.functor).obj X)).obj
        ((Functor.uncurry.obj T.functor).obj Y)).obj ((Functor.uncurry.obj T.functor).obj Z) ≅
      ((G.obj ((Functor.uncurry.obj T.functor).obj X)).obj
        ((Functor.uncurry.obj T.functor).obj Y)).obj ((Functor.uncurry.obj T.functor).obj Z))
    (hθ₁ : ∀ {X X' : M × N} (f : X ⟶ X') (Y Z : M × N),
      ((F.map ((Functor.uncurry.obj T.functor).map f)).app _).app _ ≫ (θ X' Y Z).hom =
        (θ X Y Z).hom ≫ ((G.map ((Functor.uncurry.obj T.functor).map f)).app _).app _)
    (hb₁ : ∀ (m : M) (b : B) (n : N) (Y Z : M × N),
      ((F.map (T.balancing m b n).hom).app _).app _ ≫ (θ (m, b ⊙ₗ n) Y Z).hom =
        (θ (m ⊙ᵣ b, n) Y Z).hom ≫ ((G.map (T.balancing m b n).hom).app _).app _)
    (hθ₂ : ∀ (X : M × N) {Y Y' : M × N} (f : Y ⟶ Y') (Z : M × N),
      ((F.obj _).map ((Functor.uncurry.obj T.functor).map f)).app _ ≫ (θ X Y' Z).hom =
        (θ X Y Z).hom ≫ ((G.obj _).map ((Functor.uncurry.obj T.functor).map f)).app _)
    (hb₂ : ∀ (X : M × N) (m : M) (b : B) (n : N) (Z : M × N),
      ((F.obj _).map (T.balancing m b n).hom).app _ ≫ (θ X (m, b ⊙ₗ n) Z).hom =
        (θ X (m ⊙ᵣ b, n) Z).hom ≫ ((G.obj _).map (T.balancing m b n).hom).app _)
    (hθ₃ : ∀ (X Y : M × N) {Z Z' : M × N} (f : Z ⟶ Z'),
      ((F.obj _).obj _).map ((Functor.uncurry.obj T.functor).map f) ≫ (θ X Y Z').hom =
        (θ X Y Z).hom ≫ ((G.obj _).obj _).map ((Functor.uncurry.obj T.functor).map f))
    (hb₃ : ∀ (X Y : M × N) (m : M) (b : B) (n : N),
      ((F.obj _).obj _).map (T.balancing m b n).hom ≫ (θ X Y (m, b ⊙ₗ n)).hom =
        (θ X Y (m ⊙ᵣ b, n)).hom ≫ ((G.obj _).obj _).map (T.balancing m b n).hom) :
    ∃ γ : F ≅ G, ∀ X Y Z, ((γ.hom.app ((Functor.uncurry.obj T.functor).obj X)).app
      ((Functor.uncurry.obj T.functor).obj Y)).app ((Functor.uncurry.obj T.functor).obj Z) =
        (θ X Y Z).hom := by
  have hU := hT.isRexDense_inducedFunctor hgen
  exact hU.exists_natIso₃ hU hU hL hF hG θ
    (fun f Y Z => hT.naturality_of_balanced hL (hF.2 _ _) (hG.2 _ _) (fun X => (θ X Y Z).hom)
      (fun f => hθ₁ f Y Z) (fun m b n => hb₁ m b n Y Z) f.hom)
    (fun X _ _ f Z => hT.naturality_of_balanced hL ((hF.1 _).2 _) ((hG.1 _).2 _)
      (fun Y => (θ X Y Z).hom) (fun f => hθ₂ X f Z) (fun m b n => hb₂ X m b n Z) f.hom)
    (fun X Y _ _ f => hT.naturality_of_balanced hL ((hF.1 _).1 _) ((hG.1 _).1 _)
      (fun Z => (θ X Y Z).hom) (fun f => hθ₃ X Y f) (fun m b n => hb₃ X Y m b n) f.hom)

end TensorCat.IsRelativeDeligneProduct
