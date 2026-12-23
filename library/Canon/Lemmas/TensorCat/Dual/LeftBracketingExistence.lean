/-
The re-bracketing functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x` of a triple relative Deligne tensor
product.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.BimoduleBalanced

/-!
# Existence of the re-bracketing functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x`

Let `bQ : N × K → Q` be a relative Deligne tensor product over `C`, and let
`bP : M × N → P` and `bX : P × K → X` be balanced functors over `B` and over `C`. For every
object `m` of `M` the functor `(n, x) ↦ bX (bP (m, n), x)` is balanced over `C`, through the
right lineator of `bP` and the balancing of `bX`, so that it factors through `bQ` by a right
exact linear functor `G m : Q ⥤ X`, functorially in `m`. The functor of two variables
`R (m, q) = G m q` is balanced over `B`: its balancing is prescribed at the objects
`bQ (n, x)` by the balancing of `bP` and the left lineator of `bQ`, extends to all of `Q` by
the universal property, and its laws are checked at the objects `bQ (n, x)`.

This is the mirror image of `Canon.Lemmas.TensorCat.Dual.RightBracketingExistence`.

## Main definitions and results

* `TensorCat.BalancedFunctor.restrictLeft`, `TensorCat.BalancedFunctor.restrictLeftMap`: the
  restriction `(n, x) ↦ T (F n, x)` of a balanced functor along a right module functor in the
  first variable, and the balanced transformation between two restrictions that a
  transformation of module functors induces.
* `TensorCat.LeftBracketingLift`: a lift of `(m, n, x) ↦ bX (bP (m, n), x)` along `bQ`.
* `TensorCat.exists_isLeftBracketing`: there is a `B`-balanced functor `R : M × Q → X` with
  isomorphisms `R (m, bQ (n, x)) ≅ bX (bP (m, n), x)` in the relation
  `TensorCat.IsLeftBracketing`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

namespace BalancedFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]

/-- The restriction `(n, x) ↦ T (F n, x)` of a balanced functor `T : P × K → X` along a right
exact linear functor `F : N ⥤ P` that commutes with the right actions of `C`, in the first
variable: its balancing is the lineator of `F` followed by the balancing of `T`. -/
def restrictLeft (T : BalancedFunctor k C P K X) (F : N ⥤ P) [F.RightLinear C]
    (hF : IsRightExactLinear k F) : BalancedFunctor k C N K X where
  functor := F ⋙ T.functor
  isRightExactBilinear :=
    ⟨fun n => T.isRightExactBilinear.1 (F.obj n), fun x => hF.comp (T.isRightExactBilinear.2 x)⟩
  balancing n γ x :=
    (T.functor.mapIso (Functor.RightLinear.μᵣIso F n γ).symm).app x ≪≫ T.balancing (F.obj n) γ x
  balancing_naturality {n n' γ γ' x x'} f g h := by
    change (T.functor.map (F.map (f ⊙ᵣₘ g))).app x ≫ (T.functor.obj (F.obj (n' ⊙ᵣ γ'))).map h ≫
        (T.functor.map (δᵣ F n' γ')).app x' ≫ (T.balancing (F.obj n') γ' x').hom =
      ((T.functor.map (δᵣ F n γ)).app x ≫ (T.balancing (F.obj n) γ x).hom) ≫
        (T.functor.map (F.map f)).app (γ ⊙ₗ x) ≫ (T.functor.obj (F.obj n')).map (g ⊙ₗₘ h)
    have hδ : F.map (f ⊙ᵣₘ g) ≫ δᵣ F n' γ' = δᵣ F n γ ≫ (F.map f ⊙ᵣₘ g) := by
      rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def,
        Functor.map_comp, Category.assoc, δᵣ_naturality_right, ← Category.assoc,
        δᵣ_naturality_left, Category.assoc]
    rw [Category.assoc, ← T.balancing_naturality (F.map f) g h,
      (T.functor.map (δᵣ F n' γ')).naturality_assoc h, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, hδ, Functor.map_comp, NatTrans.comp_app_assoc]
  pentagon n γ γ' x := by
    change (T.functor.map (F.map (αᵣ n γ γ').hom)).app x ≫
        ((T.functor.map (δᵣ F (n ⊙ᵣ γ) γ')).app x ≫ (T.balancing (F.obj (n ⊙ᵣ γ)) γ' x).hom) ≫
          (T.functor.map (δᵣ F n γ)).app (γ' ⊙ₗ x) ≫ (T.balancing (F.obj n) γ (γ' ⊙ₗ x)).hom =
      ((T.functor.map (δᵣ F n (γ ⊗ γ'))).app x ≫ (T.balancing (F.obj n) (γ ⊗ γ') x).hom) ≫
        (T.functor.obj (F.obj n)).map (αₗ γ γ' x).hom
    have h1 := T.balancing_naturality (δᵣ F n γ) (𝟙 γ') (𝟙 x)
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, MonoidalRightAction.actionHom_id] at h1
    simp only [Category.assoc]
    rw [← T.pentagon (F.obj n) γ γ' x, ← reassoc_of% h1, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, Category.assoc, δᵣ_associativity]
  triangle n x := by
    change ((T.functor.map (δᵣ F n (𝟙_ C))).app x ≫ (T.balancing (F.obj n) (𝟙_ C) x).hom) ≫
        (T.functor.obj (F.obj n)).map (λₗ x).hom = (T.functor.map (F.map (ρᵣ n).hom)).app x
    rw [Category.assoc, T.triangle, ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_unitality_hom]

/-- The restrictions of a balanced functor `T : P × K → X` along two right module functors
`F, F' : N ⥤ P` are related by a balanced transformation for every natural transformation
`τ : F ⟶ F'` that commutes with the lineators. -/
def restrictLeftMap (T : BalancedFunctor k C P K X) {F F' : N ⥤ P} [F.RightLinear C]
    [F'.RightLinear C] (hF : IsRightExactLinear k F) (hF' : IsRightExactLinear k F')
    (τ : F ⟶ F')
    (hτ : ∀ (n : N) (γ : C), τ.app (n ⊙ᵣ γ) ≫ δᵣ F' n γ = δᵣ F n γ ≫ τ.app n ⊵ᵣ γ) :
    T.restrictLeft F hF ⟶ T.restrictLeft F' hF' where
  natTrans := Functor.whiskerRight τ T.functor
  comm n γ x := by
    change ((T.functor.map (δᵣ F n γ)).app x ≫ (T.balancing (F.obj n) γ x).hom) ≫
        (T.functor.map (τ.app n)).app (γ ⊙ₗ x) =
      (T.functor.map (τ.app (n ⊙ᵣ γ))).app x ≫ (T.functor.map (δᵣ F' n γ)).app x ≫
        (T.balancing (F'.obj n) γ x).hom
    have h1 := T.balancing_naturality (τ.app n) (𝟙 γ) (𝟙 x)
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, MonoidalRightAction.actionHom_id] at h1
    rw [Category.assoc, ← h1, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← Functor.map_comp, hτ]

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable [MonoidalLeftAction B N]

/-- The balanced functors `(n, x) ↦ bX (bP (m, n), x)`, as a functor of the object `m` of
`M`: the restrictions of `bX` along the right module functors `n ↦ bP (m, n)`, whose
lineators are assumed natural in `m`. -/
def nestLeft (bP : BalancedFunctor k B M N P)
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] (bX : BalancedFunctor k C P K X)
    (h : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (bP.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (bP.functor.obj m') n c =
        δᵣ (bP.functor.obj m) n c ≫ (bP.functor.map f).app n ⊵ᵣ c) :
    M ⥤ BalancedFunctor k C N K X where
  obj m := bX.restrictLeft (bP.functor.obj m) (bP.isRightExactBilinear.1 m)
  map f := bX.restrictLeftMap _ _ (bP.functor.map f) (h f)
  map_id m := by
    apply Hom.ext
    ext n x
    change (bX.functor.map ((bP.functor.map (𝟙 m)).app n)).app x = 𝟙 _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    apply Hom.ext
    ext n x
    change (bX.functor.map ((bP.functor.map (f ≫ g)).app n)).app x =
      (bX.functor.map ((bP.functor.map f).app n)).app x ≫
        (bX.functor.map ((bP.functor.map g).app n)).app x
    rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    rfl

end BalancedFunctor

section Lift

variable {B C : Type u} [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
  [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]

/-- A lift along `bQ : N × K → Q` of the functor of three variables
`(m, n, x) ↦ bX (bP (m, n), x)`: right exact linear functors `G m : Q ⥤ X`, functorial in
the object `m` of `M`, with isomorphisms `φ : G m (bQ (n, x)) ≅ bX (bP (m, n), x)` that are
natural in `m`, `n` and `x` and take the balancing of `bQ` to the right lineator of `bP`
followed by the balancing of `bX`. -/
structure LeftBracketingLift (bP : BalancedFunctor k B M N P)
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] (bX : BalancedFunctor k C P K X)
    (bQ : BalancedFunctor k C N K Q) where
  /-- The functors `G m`, as a functor of `m`. -/
  G : M ⥤ Q ⥤ X
  /-- The comparison isomorphisms `G m (bQ (n, x)) ≅ bX (bP (m, n), x)`. -/
  φ (m : M) (n : N) (x : K) :
    (G.obj m).obj ((bQ.functor.obj n).obj x) ≅ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x
  /-- The functors `G m` are right exact linear. -/
  isRightExactLinear (m : M) : IsRightExactLinear k (G.obj m)
  /-- The comparison isomorphisms are natural in `m`. -/
  φ_naturality_left {m m' : M} (f : m ⟶ m') (n : N) (x : K) :
    (G.map f).app ((bQ.functor.obj n).obj x) ≫ (φ m' n x).hom =
      (φ m n x).hom ≫ (bX.functor.map ((bP.functor.map f).app n)).app x
  /-- The comparison isomorphisms are natural in `n`. -/
  φ_naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (x : K) :
    (G.obj m).map ((bQ.functor.map g).app x) ≫ (φ m n' x).hom =
      (φ m n x).hom ≫ (bX.functor.map ((bP.functor.obj m).map g)).app x
  /-- The comparison isomorphisms are natural in `x`. -/
  φ_naturality_right (m : M) (n : N) {x x' : K} (h : x ⟶ x') :
    (G.obj m).map ((bQ.functor.obj n).map h) ≫ (φ m n x').hom =
      (φ m n x).hom ≫ (bX.functor.obj ((bP.functor.obj m).obj n)).map h
  /-- The comparison isomorphisms take the balancing of `bQ` to the right lineator of `bP`
  followed by the balancing of `bX`. -/
  φ_balancing (m : M) (n : N) (γ : C) (x : K) :
    (G.obj m).map (bQ.balancing n γ x).hom ≫ (φ m n (γ ⊙ₗ x)).hom =
      (φ m (n ⊙ᵣ γ) x).hom ≫ (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) γ x).hom

attribute [reassoc] LeftBracketingLift.φ_naturality_left
  LeftBracketingLift.φ_naturality_middle LeftBracketingLift.φ_naturality_right
  LeftBracketingLift.φ_balancing

variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X} {bQ : BalancedFunctor k C N K Q}

/-- The functor of three variables `(m, n, x) ↦ bX (bP (m, n), x)` lifts along a relative
Deligne tensor product `bQ : N × K → Q`, when the right lineators of `bP` are natural in `m`
and `X` is abelian. -/
theorem IsRelativeDeligneProduct.nonempty_leftBracketingLift
    (hQ : IsRelativeDeligneProduct k bQ)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (h : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (bP.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (bP.functor.obj m') n c =
        δᵣ (bP.functor.obj m) n c ≫ (bP.functor.map f).app n ⊵ᵣ c) :
    Nonempty (LeftBracketingLift bP bX bQ) := by
  obtain ⟨G, hG, φ, h1, h2, h3, h4⟩ := hQ.exists_functor_parameter hX (bP.nestLeft bX h)
  exact ⟨⟨G, φ, hG, fun f n x => h1 f n x, fun m _ _ g x => h2 m g x,
    fun m n _ _ h => h3 m n h, fun m n γ x => h4 m n γ x⟩⟩

namespace LeftBracketingLift

variable (S : LeftBracketingLift bP bX bQ)

/-- The inverses of the comparison isomorphisms of a lift are natural in `m`. -/
@[reassoc]
theorem φ_inv_naturality_left {m m' : M} (f : m ⟶ m') (n : N) (x : K) :
    (bX.functor.map ((bP.functor.map f).app n)).app x ≫ (S.φ m' n x).inv =
      (S.φ m n x).inv ≫ (S.G.map f).app ((bQ.functor.obj n).obj x) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_left]

/-- The inverses of the comparison isomorphisms of a lift are natural in `n`. -/
@[reassoc]
theorem φ_inv_naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (x : K) :
    (bX.functor.map ((bP.functor.obj m).map g)).app x ≫ (S.φ m n' x).inv =
      (S.φ m n x).inv ≫ (S.G.obj m).map ((bQ.functor.map g).app x) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_middle]

/-- The inverses of the comparison isomorphisms of a lift are natural in `x`. -/
@[reassoc]
theorem φ_inv_naturality_right (m : M) (n : N) {x x' : K} (h : x ⟶ x') :
    (bX.functor.obj ((bP.functor.obj m).obj n)).map h ≫ (S.φ m n x').inv =
      (S.φ m n x).inv ≫ (S.G.obj m).map ((bQ.functor.obj n).map h) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_right]

/-- The inverses of the comparison isomorphisms of a lift take the right lineator of `bP`
followed by the balancing of `bX` to the balancing of `bQ`. -/
@[reassoc]
theorem φ_inv_balancing (m : M) (n : N) (γ : C) (x : K) :
    (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫ (S.φ m n (γ ⊙ₗ x)).inv =
      (S.φ m (n ⊙ᵣ γ) x).inv ≫ (S.G.obj m).map (bQ.balancing n γ x).hom := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_balancing]

/-- The functors `m ↦ G m q` of a lift are right exact linear, when every object of `Q` is a
quotient of an object `bQ (n, x)`: at these objects they are isomorphic to
`m ↦ bX (bP (m, n), x)`. -/
theorem isRightExactLinear_flip_obj (hQ : IsRelativeDeligneProduct k bQ)
    (hgen : ∀ q : Q, ∃ (n : N) (x : K) (π : (bQ.functor.obj n).obj x ⟶ q), Epi π)
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›) (q : Q) :
    IsRightExactLinear k (S.G.flip.obj q) := by
  refine hQ.isRightExactLinear_flip_obj hgen hM hX S.G S.isRightExactLinear (fun n x => ?_) q
  exact ((bP.isRightExactBilinear.2 n).comp (bX.isRightExactBilinear.2 x)).of_iso
    (NatIso.ofComponents (fun m => (S.φ m n x).symm)
      (fun {m m'} f => S.φ_inv_naturality_left f n x))

end LeftBracketingLift

end Lift

section Balancing

variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]

namespace LeftBracketingLift

variable (S : LeftBracketingLift bP bX bQ)

/-- The balancing of a lift over `B`: there is an isomorphism `G (m ⊙ᵣ β) ≅ G m (β ⊙ₗ -)`
whose components at the objects `bQ (n, x)` are the balancing of `bP` followed by the left
lineator of `bQ`. -/
theorem exists_balancingIso (hQ : IsRelativeDeligneProduct k bQ)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) (m : M) (β : B) :
    ∃ e : S.G.obj (m ⊙ᵣ β) ≅ (MonoidalLeftAction.curriedAction B Q).obj β ⋙ S.G.obj m,
      ∀ (n : N) (x : K), e.hom.app ((bQ.functor.obj n).obj x) =
        (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
          (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) := by
  refine hQ.exists_iso_of_naturality hX (S.isRightExactLinear _)
    ((hQl β).comp (S.isRightExactLinear m))
    (fun n x => S.φ (m ⊙ᵣ β) n x ≪≫ (bX.functor.mapIso (bP.balancing m β n)).app x ≪≫
      (S.φ m (β ⊙ₗ n) x).symm ≪≫
        (S.G.obj m).mapIso (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n).symm) ?_ ?_ ?_
  · intro n n' g x
    change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.map g).app x) ≫ (S.φ (m ⊙ᵣ β) n' x).hom ≫
        (bX.functor.map (bP.balancing m β n').hom).app x ≫ (S.φ m (β ⊙ₗ n') x).inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n') =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.map g).app x)
    have h1 : (bQ.functor.map (β ⊴ₗ g)).app x ≫ δₗ (bQ.functor.flip.obj x) β n' =
        δₗ (bQ.functor.flip.obj x) β n ≫ β ⊴ₗ (bQ.functor.map g).app x :=
      δₗ_naturality_right (bQ.functor.flip.obj x) β g
    rw [S.φ_naturality_middle_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      bP.balancing_naturality_right, Functor.map_comp, NatTrans.comp_app_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h1]
  · intro n x x' h
    change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.obj n).map h) ≫ (S.φ (m ⊙ᵣ β) n x').hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app x' ≫ (S.φ m (β ⊙ₗ n) x').inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x') β n) =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.obj n).map h)
    rw [S.φ_naturality_right_assoc, (bX.functor.map (bP.balancing m β n).hom).naturality_assoc,
      S.φ_inv_naturality_right_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hbQ.1 β n h]
  · intro n γ x
    change (S.G.obj (m ⊙ᵣ β)).map (bQ.balancing n γ x).hom ≫ (S.φ (m ⊙ᵣ β) n (γ ⊙ₗ x)).hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app (γ ⊙ₗ x) ≫
          (S.φ m (β ⊙ₗ n) (γ ⊙ₗ x)).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n) =
      ((S.φ (m ⊙ᵣ β) (n ⊙ᵣ γ) x).hom ≫
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (S.φ m (β ⊙ₗ (n ⊙ᵣ γ)) x).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ))) ≫
        (S.G.obj m).map (β ⊴ₗ (bQ.balancing n γ x).hom)
    have h1 := bX.balancing_naturality_left (bP.balancing m β n).hom γ x
    have h2 := hbP.2.2.2.2 m β n γ
    have h3 := hbQ.2.2.2.1 β n γ x
    have h2' : (bX.functor.map (δᵣ (bP.functor.obj (m ⊙ᵣ β)) n γ)).app x ≫
        (bX.functor.map ((bP.balancing m β n).hom ⊵ᵣ γ)).app x =
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (bX.functor.map
            ((bP.functor.obj m).map (BimoduleCategory.middleAssocIso β n γ).inv)).app x ≫
            (bX.functor.map (δᵣ (bP.functor.obj m) (β ⊙ₗ n) γ)).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [h2]
    have h3' : (bQ.functor.map (BimoduleCategory.middleAssocIso β n γ).inv).app x ≫
        (bQ.balancing (β ⊙ₗ n) γ x).hom ≫ δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n =
        δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ) ≫ β ⊴ₗ (bQ.balancing n γ x).hom := by
      rw [h3, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rw [S.φ_balancing_assoc, ← reassoc_of% h1, reassoc_of% h2', S.φ_inv_balancing_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h3']

variable (hQ : IsRelativeDeligneProduct k bQ)
  (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
  (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
  (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D)

/-- The balancing of a lift over `B`, as a natural isomorphism
`G (m ⊙ᵣ β) ≅ G m (β ⊙ₗ -)`. -/
noncomputable def balancingIso (m : M) (β : B) :
    S.G.obj (m ⊙ᵣ β) ≅ (MonoidalLeftAction.curriedAction B Q).obj β ⋙ S.G.obj m :=
  (S.exists_balancingIso hQ hX hQl hbP hbQ m β).choose

/-- The balancing isomorphisms `G (m ⊙ᵣ β) q ≅ G m (β ⊙ₗ q)` of a lift. -/
noncomputable def balancing (m : M) (β : B) (q : Q) :
    (S.G.obj (m ⊙ᵣ β)).obj q ≅ (S.G.obj m).obj (β ⊙ₗ q) :=
  (S.balancingIso hQ hX hQl hbP hbQ m β).app q

/-- The balancing isomorphism of a lift at an object `bQ (n, x)`: the balancing of `bP`
followed by the left lineator of `bQ`. -/
theorem balancing_hom (m : M) (β : B) (n : N) (x : K) :
    (S.balancing hQ hX hQl hbP hbQ m β ((bQ.functor.obj n).obj x)).hom =
      (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) :=
  (S.exists_balancingIso hQ hX hQl hbP hbQ m β).choose_spec n x

/-- The balancing isomorphisms of a lift are natural in `q`. -/
@[reassoc]
theorem balancing_naturality_right (m : M) (β : B) {q q' : Q} (h : q ⟶ q') :
    (S.G.obj (m ⊙ᵣ β)).map h ≫ (S.balancing hQ hX hQl hbP hbQ m β q').hom =
      (S.balancing hQ hX hQl hbP hbQ m β q).hom ≫ (S.G.obj m).map (β ⊴ₗ h) :=
  (S.balancingIso hQ hX hQl hbP hbQ m β).hom.naturality h

/-- The balancing isomorphisms of a lift are natural in `m` and in `β`. -/
theorem balancing_naturality_left {m m' : M} {β β' : B} (f : m ⟶ m') (g : β ⟶ β') (q : Q) :
    (S.G.map (f ⊙ᵣₘ g)).app q ≫ (S.balancing hQ hX hQl hbP hbQ m' β' q).hom =
      (S.balancing hQ hX hQl hbP hbQ m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫
        (S.G.obj m').map (g ⊵ₗ q) := by
  have key : S.G.map (f ⊙ᵣₘ g) ≫ (S.balancingIso hQ hX hQl hbP hbQ m' β').hom =
      (S.balancingIso hQ hX hQl hbP hbQ m β).hom ≫
        Functor.whiskerLeft ((MonoidalLeftAction.curriedAction B Q).obj β) (S.G.map f) ≫
          Functor.whiskerRight ((MonoidalLeftAction.curriedAction B Q).map g) (S.G.obj m') := by
    refine hQ.natTrans_ext hX (S.isRightExactLinear _)
      ((hQl β').comp (S.isRightExactLinear m')) (fun n x => ?_)
    change (S.G.map (f ⊙ᵣₘ g)).app ((bQ.functor.obj n).obj x) ≫
        (S.balancing hQ hX hQl hbP hbQ m' β' ((bQ.functor.obj n).obj x)).hom =
      (S.balancing hQ hX hQl hbP hbQ m β ((bQ.functor.obj n).obj x)).hom ≫
        (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) ≫
          (S.G.obj m').map (g ⊵ₗ (bQ.functor.obj n).obj x)
    rw [S.balancing_hom, S.balancing_hom]
    have h1 : (bX.functor.map ((bP.functor.map (f ⊙ᵣₘ g)).app n)).app x ≫
        (bX.functor.map (bP.balancing m' β' n).hom).app x =
        (bX.functor.map (bP.balancing m β n).hom).app x ≫
          (bX.functor.map ((bP.functor.map f).app (β ⊙ₗ n))).app x ≫
            (bX.functor.map ((bP.functor.obj m').map (g ⊵ₗ n))).app x := by
      have h := bP.balancing_naturality f g (𝟙 n)
      rw [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_def,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [h]
    have h2 : (bQ.functor.map (g ⊵ₗ n)).app x ≫ δₗ (bQ.functor.flip.obj x) β' n =
        δₗ (bQ.functor.flip.obj x) β n ≫ g ⊵ₗ (bQ.functor.obj n).obj x :=
      δₗ_naturality_left (bQ.functor.flip.obj x) g n
    have h3 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
        (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) =
        (S.G.map f).app ((bQ.functor.obj (β ⊙ₗ n)).obj x) ≫
          (S.G.obj m').map (δₗ (bQ.functor.flip.obj x) β n) :=
      (S.G.map f).naturality (δₗ (bQ.functor.flip.obj x) β n)
    rw [S.φ_naturality_left_assoc, reassoc_of% h1, S.φ_inv_naturality_middle_assoc,
      S.φ_inv_naturality_left_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% h3, ← Functor.map_comp, ← Functor.map_comp, h2]
  exact congrArg (fun t => t.app q) key

/-- The balancing isomorphisms of a lift satisfy the pentagon. -/
theorem balancing_pentagon (m : M) (β β' : B) (q : Q) :
    (S.G.map (αᵣ m β β').hom).app q ≫ (S.balancing hQ hX hQl hbP hbQ (m ⊙ᵣ β) β' q).hom ≫
        (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ q)).hom =
      (S.balancing hQ hX hQl hbP hbQ m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom := by
  refine hQ.eq_of_naturality hX (H := S.G.obj (m ⊙ᵣ (β ⊗ β')))
    (H' := (MonoidalLeftAction.curriedAction B Q).obj β' ⋙
      (MonoidalLeftAction.curriedAction B Q).obj β ⋙ S.G.obj m)
    (S.isRightExactLinear _) ((hQl β').comp ((hQl β).comp (S.isRightExactLinear m)))
    (a := fun q => (S.G.map (αᵣ m β β').hom).app q ≫
      (S.balancing hQ hX hQl hbP hbQ (m ⊙ᵣ β) β' q).hom ≫
        (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ q)).hom)
    (b := fun q => (S.balancing hQ hX hQl hbP hbQ m (β ⊗ β') q).hom ≫
      (S.G.obj m).map (αₗ β β' q).hom) ?_ ?_ ?_ q
  · intro q q' u
    change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map u ≫ (S.G.map (αᵣ m β β').hom).app q' ≫
        (S.balancing hQ hX hQl hbP hbQ (m ⊙ᵣ β) β' q').hom ≫
          (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ q')).hom =
      ((S.G.map (αᵣ m β β').hom).app q ≫ (S.balancing hQ hX hQl hbP hbQ (m ⊙ᵣ β) β' q).hom ≫
        (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ q)).hom) ≫ (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ u)
    rw [(S.G.map (αᵣ m β β').hom).naturality_assoc, S.balancing_naturality_right_assoc,
      S.balancing_naturality_right]
    simp only [Category.assoc]
  · intro q q' u
    change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map u ≫
        (S.balancing hQ hX hQl hbP hbQ m (β ⊗ β') q').hom ≫ (S.G.obj m).map (αₗ β β' q').hom =
      ((S.balancing hQ hX hQl hbP hbQ m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom) ≫
        (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ u)
    have h1 : (β ⊗ β') ⊴ₗ u ≫ (αₗ β β' q').hom = (αₗ β β' q).hom ≫ β ⊴ₗ β' ⊴ₗ u := by
      rw [MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [S.balancing_naturality_right_assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, h1]
  · intro n x
    change (S.G.map (αᵣ m β β').hom).app ((bQ.functor.obj n).obj x) ≫
        (S.balancing hQ hX hQl hbP hbQ (m ⊙ᵣ β) β' ((bQ.functor.obj n).obj x)).hom ≫
          (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
      (S.balancing hQ hX hQl hbP hbQ m (β ⊗ β') ((bQ.functor.obj n).obj x)).hom ≫
        (S.G.obj m).map (αₗ β β' ((bQ.functor.obj n).obj x)).hom
    have hn : (S.G.obj (m ⊙ᵣ β)).map (δₗ (bQ.functor.flip.obj x) β' n) ≫
        (S.balancing hQ hX hQl hbP hbQ m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
        (S.balancing hQ hX hQl hbP hbQ m β ((bQ.functor.obj (β' ⊙ₗ n)).obj x)).hom ≫
          (S.G.obj m).map (β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n) :=
      S.balancing_naturality_right hQ hX hQl hbP hbQ m β (δₗ (bQ.functor.flip.obj x) β' n)
    have hp : (bX.functor.map ((bP.functor.map (αᵣ m β β').hom).app n)).app x ≫
        (bX.functor.map (bP.balancing (m ⊙ᵣ β) β' n).hom).app x ≫
          (bX.functor.map (bP.balancing m β (β' ⊙ₗ n)).hom).app x =
        (bX.functor.map (bP.balancing m (β ⊗ β') n).hom).app x ≫
          (bX.functor.map ((bP.functor.obj m).map (αₗ β β' n).hom)).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [bP.pentagon]
    have ha : (bQ.functor.map (αₗ β β' n).hom).app x ≫
        δₗ (bQ.functor.flip.obj x) β (β' ⊙ₗ n) ≫ β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n =
        δₗ (bQ.functor.flip.obj x) (β ⊗ β') n ≫ (αₗ β β' ((bQ.functor.obj n).obj x)).hom :=
      (δₗ_associativity (bQ.functor.flip.obj x) β β' n).symm
    rw [S.balancing_hom, S.balancing_hom]
    simp only [Category.assoc]
    rw [hn, S.balancing_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [S.φ_naturality_left_assoc, reassoc_of% hp, S.φ_inv_naturality_middle_assoc]
    simp only [← Functor.map_comp]
    rw [ha]

/-- The balancing isomorphisms of a lift satisfy the triangle. -/
theorem balancing_triangle (m : M) (q : Q) :
    (S.balancing hQ hX hQl hbP hbQ m (𝟙_ B) q).hom ≫ (S.G.obj m).map (λₗ q).hom =
      (S.G.map (ρᵣ m).hom).app q := by
  refine hQ.eq_of_naturality hX (H := S.G.obj (m ⊙ᵣ 𝟙_ B)) (H' := S.G.obj m)
    (S.isRightExactLinear _) (S.isRightExactLinear m)
    (a := fun q => (S.balancing hQ hX hQl hbP hbQ m (𝟙_ B) q).hom ≫
      (S.G.obj m).map (λₗ q).hom)
    (b := fun q => (S.G.map (ρᵣ m).hom).app q) ?_ ?_ ?_ q
  · intro q q' u
    rw [S.balancing_naturality_right_assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]
  · intro q q' u
    exact (S.G.map (ρᵣ m).hom).naturality u
  · intro n x
    have hu : δₗ (bQ.functor.flip.obj x) (𝟙_ B) n ≫ (λₗ ((bQ.functor.obj n).obj x)).hom =
        (bQ.functor.map (λₗ n).hom).app x :=
      δₗ_unitality_hom (bQ.functor.flip.obj x) n
    have ht : (bX.functor.map (bP.balancing m (𝟙_ B) n).hom).app x ≫
        (bX.functor.map ((bP.functor.obj m).map (λₗ n).hom)).app x =
        (bX.functor.map ((bP.functor.map (ρᵣ m).hom).app n)).app x := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, bP.triangle]
    rw [S.balancing_hom]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hu, ← S.φ_inv_naturality_middle, reassoc_of% ht, ← S.φ_naturality_left_assoc,
      Iso.hom_inv_id, Category.comp_id]

variable (hgen : ∀ q : Q, ∃ (n : N) (x : K) (π : (bQ.functor.obj n).obj x ⟶ q), Epi π)
  (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)

/-- The `B`-balanced functor `(m, q) ↦ G m q` of a lift, when every object of `Q` is a
quotient of an object `bQ (n, x)`. -/
noncomputable def balancedFunctor : BalancedFunctor k B M Q X where
  functor := S.G
  isRightExactBilinear := ⟨S.isRightExactLinear, S.isRightExactLinear_flip_obj hQ hgen hM hX⟩
  balancing m β q := S.balancing hQ hX hQl hbP hbQ m β q
  balancing_naturality {m m' β β' q q'} f g h := by
    rw [S.balancing_naturality_right, ← Category.assoc, S.balancing_naturality_left,
      MonoidalLeftAction.actionHom_def, Functor.map_comp]
    simp only [Category.assoc]
  pentagon m β β' q := S.balancing_pentagon hQ hX hQl hbP hbQ m β β' q
  triangle m q := S.balancing_triangle hQ hX hQl hbP hbQ m q

end LeftBracketingLift

/-- The re-bracketing functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x` exists. Let `bP : M × N → P` and
`bQ : N × K → Q` be balanced functors of bimodule categories, over `B` and over `C`, and
let `bX : P × K → X` be balanced over `C`. If `bQ` is a relative Deligne tensor product all
of whose objects are quotients of objects `bQ (n, x)`, the categories `M` and `X` are
abelian and the action of `B` on `Q` is right exact linear in `Q`, then there are a
`B`-balanced functor `R : M × Q → X` and isomorphisms `R (m, bQ (n, x)) ≅ bX (bP (m, n), x)`
in the relation `IsLeftBracketing`. -/
theorem exists_isLeftBracketing (hQ : IsRelativeDeligneProduct k bQ)
    (hgen : ∀ q : Q, ∃ (n : N) (x : K) (π : (bQ.functor.obj n).obj x ⟶ q), Epi π)
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k B M Q X)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
        (bX.functor.obj ((bP.functor.obj m).obj n)).obj x),
      IsLeftBracketing bP bX bQ R ψ := by
  obtain ⟨S⟩ := hQ.nonempty_leftBracketingLift (bP := bP) (bX := bX) hX
    (fun f n c => hbP.2.1 f n c)
  refine ⟨S.balancedFunctor hQ hX hQl hbP hbQ hgen hM, S.φ, S.φ_naturality_left,
    S.φ_naturality_middle, S.φ_naturality_right, fun m β n x => ?_, S.φ_balancing⟩
  change (S.balancing hQ hX hQl hbP hbQ m β ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ (S.φ m (β ⊙ₗ n) x).hom =
    (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x
  have h1 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id]
  rw [S.balancing_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end Balancing

end TensorCat
