/-
The re-bracketing functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)` of a triple relative Deligne tensor
product.
-/
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.BimoduleBalanced

/-!
# Existence of the re-bracketing functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)`

Let `bP : M × N → P` be a relative Deligne tensor product over `B`, and let
`bQ : N × K → Q` and `bY : M × Q → Y` be balanced functors over `C` and over `B`. For every
object `x` of `K` the functor `(m, n) ↦ bY (m, bQ (n, x))` is balanced over `B`, through the
balancing of `bY` and the left lineator of `bQ`, so that it factors through `bP` by a right
exact linear functor `G x : P ⥤ Y`, functorially in `x`. The functor of two variables
`R (p, x) = G x p` is balanced over `C`: its balancing is prescribed at the objects
`bP (m, n)` by the right lineator of `bP` and the balancing of `bQ`, extends to all of `P` by
the universal property, and its laws are checked at the objects `bP (m, n)`.

## Main definitions and results

* `TensorCat.BalancedFunctor.restrictRightMap`: the balanced transformation between the
  restrictions of a balanced functor along two left module functors in the second variable
  (`TensorCat.BalancedFunctor.restrictRight`) that a transformation of module functors
  induces.
* `TensorCat.RightBracketingLift`: a lift of `(m, n, x) ↦ bY (m, bQ (n, x))` along `bP`.
* `TensorCat.exists_isRightBracketing`: there is a `C`-balanced functor `R : P × K → Y` with
  isomorphisms `R (bP (m, n), x) ≅ bY (m, bQ (n, x))` in the relation
  `TensorCat.IsRightBracketing`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Restrict

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction B Q]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]

namespace BalancedFunctor

/-- The restriction `(m, n) ↦ T (m, G n)` of a balanced functor `T : M × Q → Y` along a left
module functor `G : N ⥤ Q` in the second variable. -/
private def restrictRight (T : BalancedFunctor k B M Q Y) (G : N ⥤ Q) [G.LeftLinear B]
    (hG : IsRightExactLinear k G) : BalancedFunctor k B M N Y where
  functor := T.functor ⋙ (Functor.whiskeringLeft N Q Y).obj G
  isRightExactBilinear :=
    ⟨fun m => hG.comp (T.isRightExactBilinear.1 m), fun n => T.isRightExactBilinear.2 (G.obj n)⟩
  balancing := fun m β n => T.balancing m β (G.obj n) ≪≫
    (T.functor.obj m).mapIso (Functor.LeftLinear.μₗIso G β n)
  balancing_naturality := fun {m m' β β' n n'} f g h => by
    have h1 : (T.functor.map (f ⊙ᵣₘ g)).app (G.obj n) ≫
        (T.functor.obj (m' ⊙ᵣ β')).map (G.map h) ≫ (T.balancing m' β' (G.obj n')).hom =
      (T.balancing m β (G.obj n)).hom ≫ (T.functor.map f).app (β ⊙ₗ G.obj n) ≫
        (T.functor.obj m').map (g ⊙ₗₘ G.map h) := T.balancing_naturality f g (G.map h)
    have h2 : (g ⊙ₗₘ G.map h) ≫ μₗ G β' n' = μₗ G β n ≫ G.map (g ⊙ₗₘ h) := by
      rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def,
        Functor.map_comp, Category.assoc, μₗ_naturality_right G β' h,
        reassoc_of% (μₗ_naturality_left G g n)]
    have h3 := (T.functor.map f).naturality (μₗ G β n)
    have h4 := congrArg (T.functor.obj m').map h2
    simp only [Functor.map_comp] at h4
    change (T.functor.map (f ⊙ᵣₘ g)).app (G.obj n) ≫
        (T.functor.obj (m' ⊙ᵣ β')).map (G.map h) ≫ (T.balancing m' β' (G.obj n')).hom ≫
          (T.functor.obj m').map (μₗ G β' n') =
      ((T.balancing m β (G.obj n)).hom ≫ (T.functor.obj m).map (μₗ G β n)) ≫
        (T.functor.map f).app (G.obj (β ⊙ₗ n)) ≫ (T.functor.obj m').map (G.map (g ⊙ₗₘ h))
    rw [reassoc_of% h1, h4, Category.assoc, reassoc_of% h3]
  pentagon := fun m β β' n => by
    have h1 := T.pentagon m β β' (G.obj n)
    have h2 := T.balancing_naturality_right m β (μₗ G β' n)
    have h3 := congrArg (T.functor.obj m).map (μₗ_associativity G β β' n)
    simp only [Functor.map_comp] at h3
    change (T.functor.map (αᵣ m β β').hom).app (G.obj n) ≫
        ((T.balancing (m ⊙ᵣ β) β' (G.obj n)).hom ≫
          (T.functor.obj (m ⊙ᵣ β)).map (μₗ G β' n)) ≫
        (T.balancing m β (G.obj (β' ⊙ₗ n))).hom ≫
          (T.functor.obj m).map (μₗ G β (β' ⊙ₗ n)) =
      ((T.balancing m (β ⊗ β') (G.obj n)).hom ≫ (T.functor.obj m).map (μₗ G (β ⊗ β') n)) ≫
        (T.functor.obj m).map (G.map (αₗ β β' n).hom)
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, h3]
  triangle := fun m n => by
    have h1 := T.triangle m (G.obj n)
    have h2 := congrArg (T.functor.obj m).map (μₗ_unitality (C := B) G n)
    simp only [Functor.map_comp] at h2
    change ((T.balancing m (𝟙_ B) (G.obj n)).hom ≫ (T.functor.obj m).map (μₗ G (𝟙_ B) n)) ≫
        (T.functor.obj m).map (G.map (λₗ[B] n).hom) =
      (T.functor.map (ρᵣ[B] m).hom).app (G.obj n)
    rw [Category.assoc, ← h2]
    exact h1

/-- The restrictions of a balanced functor `T : M × Q → Y` along two left module functors
`G, G' : N ⥤ Q` are related by a balanced transformation for every natural transformation
`τ : G ⟶ G'` that commutes with the lineators. -/
def restrictRightMap (T : BalancedFunctor k B M Q Y) {G G' : N ⥤ Q} [G.LeftLinear B]
    [G'.LeftLinear B] (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (τ : G ⟶ G')
    (hτ : ∀ (β : B) (n : N), μₗ G β n ≫ τ.app (β ⊙ₗ n) = β ⊴ₗ τ.app n ≫ μₗ G' β n) :
    T.restrictRight G hG ⟶ T.restrictRight G' hG' where
  natTrans := Functor.whiskerLeft T.functor ((Functor.whiskeringLeft N Q Y).map τ)
  comm m β n := by
    change ((T.balancing m β (G.obj n)).hom ≫ (T.functor.obj m).map (μₗ G β n)) ≫
        (T.functor.obj m).map (τ.app (β ⊙ₗ n)) =
      (T.functor.obj (m ⊙ᵣ β)).map (τ.app n) ≫
        (T.balancing m β (G'.obj n)).hom ≫ (T.functor.obj m).map (μₗ G' β n)
    have h1 := T.balancing_naturality_right m β (τ.app n)
    have h2 := congrArg (T.functor.obj m).map (hτ β n)
    simp only [Functor.map_comp] at h2
    rw [Category.assoc, h2, reassoc_of% h1]

end BalancedFunctor

end Restrict

section Lift

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}

/-- A commutative square with two inverse isomorphisms as opposite sides gives the square
with the isomorphisms themselves. -/
private theorem comp_hom_eq_of_comp_inv_eq {E : Type u} [Category.{v} E] {a b a' b' : E}
    (i : a ≅ b) (j : a' ≅ b') {s : b ⟶ b'} {t : a ⟶ a'} (e : s ≫ j.inv = i.inv ≫ t) :
    t ≫ j.hom = i.hom ≫ s := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← e, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The right lineator of a balanced functor of bimodule categories is natural in the first
variable. -/
private theorem μᵣ_naturality_fst (hbP : bP.IsBimoduleBalanced A C) {m m' : M} (f : m ⟶ m')
    (n : N) (γ : C) :
    (bP.functor.map f).app n ⊵ᵣ γ ≫ μᵣ (bP.functor.obj m') n γ =
      μᵣ (bP.functor.obj m) n γ ≫ (bP.functor.map f).app (n ⊙ᵣ γ) := by
  obtain ⟨-, h1, -⟩ := hbP
  have h2 := comp_hom_eq_of_comp_inv_eq (Functor.RightLinear.μᵣIso (bP.functor.obj m) n γ)
    (Functor.RightLinear.μᵣIso (bP.functor.obj m') n γ) (h1 f n γ)
  exact h2

/-- The left lineator of a balanced functor of bimodule categories is natural in the second
variable. -/
private theorem μₗ_naturality_snd (hbQ : bQ.IsBimoduleBalanced B D) (β : B) (n : N) {x x' : K}
    (h : x ⟶ x') :
    β ⊴ₗ (bQ.functor.obj n).map h ≫ μₗ (bQ.functor.flip.obj x') β n =
      μₗ (bQ.functor.flip.obj x) β n ≫ (bQ.functor.obj (β ⊙ₗ n)).map h := by
  obtain ⟨h1, -⟩ := hbQ
  have h2 := comp_hom_eq_of_comp_inv_eq (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n)
    (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x') β n) (h1 β n h)
  exact h2

/-- The right lineator of a balanced functor of bimodule categories is compatible with the
balancing. -/
private theorem μᵣ_balancing (hbP : bP.IsBimoduleBalanced A C) (m : M) (β : B) (n : N)
    (γ : C) :
    (bP.balancing m β n).hom ⊵ᵣ γ ≫ μᵣ (bP.functor.obj m) (β ⊙ₗ n) γ =
      μᵣ (bP.functor.obj (m ⊙ᵣ β)) n γ ≫ (bP.balancing m β (n ⊙ᵣ γ)).hom ≫
        (bP.functor.obj m).map (BimoduleCategory.middleAssocIso β n γ).inv := by
  obtain ⟨-, -, -, -, h1⟩ := hbP
  have h2 := (Category.assoc _ _ _).trans (h1 m β n γ)
  have h3 := comp_hom_eq_of_comp_inv_eq
    (Functor.RightLinear.μᵣIso (bP.functor.obj (m ⊙ᵣ β)) n γ)
    (Functor.RightLinear.μᵣIso (bP.functor.obj m) (β ⊙ₗ n) γ) h2
  exact h3

/-- The left lineator of a balanced functor of bimodule categories is compatible with the
balancing. -/
private theorem μₗ_balancing (hbQ : bQ.IsBimoduleBalanced B D) (β : B) (n : N) (γ : C)
    (x : K) :
    μₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ) ≫
        (bQ.functor.map (BimoduleCategory.middleAssocIso β n γ).inv).app x ≫
          (bQ.balancing (β ⊙ₗ n) γ x).hom =
      β ⊴ₗ (bQ.balancing n γ x).hom ≫ μₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n := by
  obtain ⟨-, -, -, h1, -⟩ := hbQ
  have h2 := (Iso.inv_comp_eq
    ((bQ.functor.mapIso (BimoduleCategory.middleAssocIso β n γ)).app x)).2 (h1 β n γ x)
  have h3 := (Category.assoc _ _ _).trans h2
  have h4 := comp_hom_eq_of_comp_inv_eq
    (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β (n ⊙ᵣ γ))
    (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj (γ ⊙ₗ x)) β n) h3
  exact h4.symm

variable (bY) in
/-- The balanced functors `(m, n) ↦ bY (m, bQ (n, x))`, as a functor of the object `x` of
`K`: the restrictions of `bY` along the left module functors `n ↦ bQ (n, x)`. -/
noncomputable def BalancedFunctor.nestRight (hbQ : bQ.IsBimoduleBalanced B D) :
    K ⥤ BalancedFunctor k B M N Y where
  obj x := bY.restrictRight (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x)
  map {x x'} h := bY.restrictRightMap (bQ.isRightExactBilinear.2 x)
    (bQ.isRightExactBilinear.2 x') (bQ.functor.flip.map h)
    (fun β n => (μₗ_naturality_snd hbQ β n h).symm)
  map_id x := by
    apply BalancedFunctor.Hom.ext
    ext m n
    change (bY.functor.obj m).map ((bQ.functor.flip.map (𝟙 x)).app n) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  map_comp {x x' x''} h h' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    change (bY.functor.obj m).map ((bQ.functor.flip.map (h ≫ h')).app n) =
      (bY.functor.obj m).map ((bQ.functor.flip.map h).app n) ≫
        (bY.functor.obj m).map ((bQ.functor.flip.map h').app n)
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp]

variable (bP bQ bY) in
/-- A lift along `bP : M × N → P` of the functor of three variables
`(m, n, x) ↦ bY (m, bQ (n, x))`: right exact linear functors `G x : P ⥤ Y`, functorial in
the object `x` of `K`, with isomorphisms `φ : G x (bP (m, n)) ≅ bY (m, bQ (n, x))` that are
natural in `x`, `m` and `n` and take the balancing of `bP` to that of `bY` followed by the
left lineator of `bQ`. -/
structure RightBracketingLift where
  /-- The functors `G x`, as a functor of `x`. -/
  G : K ⥤ P ⥤ Y
  /-- The comparison isomorphisms `G x (bP (m, n)) ≅ bY (m, bQ (n, x))`. -/
  φ (x : K) (m : M) (n : N) :
    (G.obj x).obj ((bP.functor.obj m).obj n) ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)
  isRightExactLinear (x : K) : IsRightExactLinear k (G.obj x)
  φ_naturality_left {x x' : K} (h : x ⟶ x') (m : M) (n : N) :
    (G.map h).app ((bP.functor.obj m).obj n) ≫ (φ x' m n).hom =
      (φ x m n).hom ≫ (bY.functor.obj m).map ((bQ.functor.obj n).map h)
  φ_naturality_middle (x : K) {m m' : M} (f : m ⟶ m') (n : N) :
    (G.obj x).map ((bP.functor.map f).app n) ≫ (φ x m' n).hom =
      (φ x m n).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x)
  φ_naturality_right (x : K) (m : M) {n n' : N} (g : n ⟶ n') :
    (G.obj x).map ((bP.functor.obj m).map g) ≫ (φ x m n').hom =
      (φ x m n).hom ≫ (bY.functor.obj m).map ((bQ.functor.map g).app x)
  φ_balancing (x : K) (m : M) (β : B) (n : N) :
    (G.obj x).map (bP.balancing m β n).hom ≫ (φ x m (β ⊙ₗ n)).hom =
      (φ x (m ⊙ᵣ β) n).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
        (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n)

omit [MonoidalRightAction C P] [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The functor of three variables `(m, n, x) ↦ bY (m, bQ (n, x))` lifts along a relative
Deligne tensor product `bP : M × N → P`. -/
theorem IsRelativeDeligneProduct.nonempty_rightBracketingLift
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbQ : bQ.IsBimoduleBalanced B D) : Nonempty (RightBracketingLift bP bQ bY) := by
  obtain ⟨G, hG, φ, h₁, h₂, h₃, h₄⟩ :=
    hP.exists_functor_parameter hY (BalancedFunctor.nestRight bY hbQ)
  exact ⟨{ G := G
           φ := φ
           isRightExactLinear := hG
           φ_naturality_left := h₁
           φ_naturality_middle := h₂
           φ_naturality_right := h₃
           φ_balancing := h₄ }⟩

namespace RightBracketingLift

variable (S : RightBracketingLift bP bQ bY)

omit [BimoduleCategory B C N] [MonoidalRightAction C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The inverses of the comparison isomorphisms of a lift are natural in `x`. -/
theorem φ_inv_naturality_left {x x' : K} (h : x ⟶ x') (m : M) (n : N) :
    (bY.functor.obj m).map ((bQ.functor.obj n).map h) ≫ (S.φ x' m n).inv =
      (S.φ x m n).inv ≫ (S.G.map h).app ((bP.functor.obj m).obj n) := by
  rw [Iso.comp_inv_eq, Category.assoc, S.φ_naturality_left, Iso.inv_hom_id_assoc]

omit [BimoduleCategory B C N] [MonoidalRightAction C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The inverses of the comparison isomorphisms of a lift are natural in `m`. -/
theorem φ_inv_naturality_middle (x : K) {m m' : M} (f : m ⟶ m') (n : N) :
    (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫ (S.φ x m' n).inv =
      (S.φ x m n).inv ≫ (S.G.obj x).map ((bP.functor.map f).app n) := by
  rw [Iso.comp_inv_eq, Category.assoc, S.φ_naturality_middle, Iso.inv_hom_id_assoc]

omit [BimoduleCategory B C N] [MonoidalRightAction C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The inverses of the comparison isomorphisms of a lift are natural in `n`. -/
theorem φ_inv_naturality_right (x : K) (m : M) {n n' : N} (g : n ⟶ n') :
    (bY.functor.obj m).map ((bQ.functor.map g).app x) ≫ (S.φ x m n').inv =
      (S.φ x m n).inv ≫ (S.G.obj x).map ((bP.functor.obj m).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, S.φ_naturality_right, Iso.inv_hom_id_assoc]

omit [BimoduleCategory B C N] [MonoidalRightAction C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The inverses of the comparison isomorphisms of a lift take the balancing of `bY`
followed by the lineator of `bQ` to the balancing of `bP`. -/
theorem φ_inv_balancing (x : K) (m : M) (β : B) (n : N) :
    (bY.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
        (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ (S.φ x m (β ⊙ₗ n)).inv =
      (S.φ x (m ⊙ᵣ β) n).inv ≫ (S.G.obj x).map (bP.balancing m β n).hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    S.φ_balancing]

omit [BimoduleCategory B C N] [MonoidalRightAction C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- In a lift of `(m, n, x) ↦ bY (m, bQ (n, x))` along a relative Deligne tensor product
`bP` whose objects are quotients of the objects `bP (m, n)`, the functors `x ↦ G x p` are
right exact linear. -/
theorem isRightExactLinear_flip_obj (hP : IsRelativeDeligneProduct k bP)
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (bP.functor.obj m).obj n ⟶ p), Epi π)
    (hK : ∃ a : Abelian K, a.toPreadditive = ‹Preadditive K›)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›) (p : P) :
    IsRightExactLinear k (S.G.flip.obj p) :=
  hP.isRightExactLinear_flip_obj hgen hK hY S.G S.isRightExactLinear (fun m n =>
    IsRightExactLinear.of_iso
      (NatIso.ofComponents (fun x => (S.φ x m n).symm)
        (fun h => S.φ_inv_naturality_left h m n))
      ((bQ.isRightExactBilinear.1 n).comp (bY.isRightExactBilinear.1 m))) p

/-- The balancing over `C` of a lift of `(m, n, x) ↦ bY (m, bQ (n, x))`, at the objects
`bP (m, n)`: the composite
`G x (bP (m, n) ⊙ᵣ γ) ≅ G x (bP (m, n ⊙ᵣ γ)) ≅ bY (m, bQ (n ⊙ᵣ γ, x)) ≅ bY (m, bQ (n, γ ⊙ₗ x))
≅ G (γ ⊙ₗ x) (bP (m, n))` of the right lineator of `bP`, the comparison isomorphisms and the
balancing of `bQ`. -/
def balGen (γ : C) (x : K) (m : M) (n : N) :
    (S.G.obj x).obj ((bP.functor.obj m).obj n ⊙ᵣ γ) ≅
      (S.G.obj (γ ⊙ₗ x)).obj ((bP.functor.obj m).obj n) :=
  (S.G.obj x).mapIso (Functor.RightLinear.μᵣIso (bP.functor.obj m) n γ) ≪≫
    S.φ x m (n ⊙ᵣ γ) ≪≫ (bY.functor.obj m).mapIso (bQ.balancing n γ x) ≪≫
      (S.φ (γ ⊙ₗ x) m n).symm

omit [BimoduleCategory B C N] in
/-- The forward direction of the balancing at the objects `bP (m, n)`. -/
theorem balGen_hom (γ : C) (x : K) (m : M) (n : N) :
    (S.balGen γ x m n).hom =
      (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ) ≫ (S.φ x m (n ⊙ᵣ γ)).hom ≫
        (bY.functor.obj m).map (bQ.balancing n γ x).hom ≫ (S.φ (γ ⊙ₗ x) m n).inv :=
  rfl

/-- The balancing at the objects `bP (m, n)` is natural in `m`. -/
theorem balGen_naturality_left (hbP : bP.IsBimoduleBalanced A C) (γ : C) (x : K)
    {m m' : M} (f : m ⟶ m') (n : N) :
    (S.G.obj x).map ((bP.functor.map f).app n ⊵ᵣ γ) ≫ (S.balGen γ x m' n).hom =
      (S.balGen γ x m n).hom ≫ (S.G.obj (γ ⊙ₗ x)).map ((bP.functor.map f).app n) := by
  have h1 := congrArg (S.G.obj x).map (μᵣ_naturality_fst hbP f n γ)
  have h2 := S.φ_naturality_middle x f (n ⊙ᵣ γ)
  have h3 := (bY.functor.map f).naturality (bQ.balancing n γ x).hom
  have h4 := S.φ_inv_naturality_middle (γ ⊙ₗ x) f n
  simp only [Functor.map_comp] at h1
  rw [balGen_hom, balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing at the objects `bP (m, n)` is natural in `n`. -/
theorem balGen_naturality_right (γ : C) (x : K) (m : M) {n n' : N} (g : n ⟶ n') :
    (S.G.obj x).map ((bP.functor.obj m).map g ⊵ᵣ γ) ≫ (S.balGen γ x m n').hom =
      (S.balGen γ x m n).hom ≫ (S.G.obj (γ ⊙ₗ x)).map ((bP.functor.obj m).map g) := by
  have h1 := congrArg (S.G.obj x).map (μᵣ_naturality_left (bP.functor.obj m) g γ)
  have h2 := S.φ_naturality_right x m (g ⊵ᵣ γ)
  have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_left g γ x)
  have h4 := S.φ_inv_naturality_right (γ ⊙ₗ x) m g
  simp only [Functor.map_comp] at h1 h3
  rw [balGen_hom, balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The balancing at the objects `bP (m, n)` is compatible with the balancing of `bP` over
`B`. -/
theorem balGen_balancing (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D)
    (γ : C) (x : K) (m : M) (β : B) (n : N) :
    (S.G.obj x).map ((bP.balancing m β n).hom ⊵ᵣ γ) ≫ (S.balGen γ x m (β ⊙ₗ n)).hom =
      (S.balGen γ x (m ⊙ᵣ β) n).hom ≫ (S.G.obj (γ ⊙ₗ x)).map (bP.balancing m β n).hom := by
  have h1 := congrArg (S.G.obj x).map (μᵣ_balancing hbP m β n γ)
  have h2 := S.φ_naturality_right x m (BimoduleCategory.middleAssocIso β n γ).inv
  have h3 := S.φ_balancing x m β (n ⊙ᵣ γ)
  have h4 := congrArg (bY.functor.obj m).map (μₗ_balancing hbQ β n γ x)
  have h5 := bY.balancing_naturality_right m β (bQ.balancing n γ x).hom
  have h6 := S.φ_inv_balancing (γ ⊙ₗ x) m β n
  simp only [Functor.map_comp] at h1 h4
  rw [balGen_hom, balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, ← h6,
    reassoc_of% h5]

/-- The balancing over `C` of a lift of `(m, n, x) ↦ bY (m, bQ (n, x))` along a relative
Deligne tensor product `bP`: the values at the objects `bP (m, n)` extend to isomorphisms
`G x (p ⊙ᵣ γ) ≅ G (γ ⊙ₗ x) p`, natural in the object `p` of `P`. -/
theorem exists_balIso (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) (γ : C) (x : K) :
    ∃ ι : ∀ p : P, (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p,
      (∀ {p p' : P} (f : p ⟶ p'),
        (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι p').hom = (ι p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f) ∧
      ∀ (m : M) (n : N), (ι ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom := by
  obtain ⟨φ, hφ⟩ := hP.exists_iso_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj γ ⋙ S.G.obj x) (H' := S.G.obj (γ ⊙ₗ x))
    ((hPr γ).comp (S.isRightExactLinear x)) (S.isRightExactLinear (γ ⊙ₗ x))
    (fun m n => S.balGen γ x m n) (fun f n => S.balGen_naturality_left hbP γ x f n)
    (fun m _ _ g => S.balGen_naturality_right γ x m g)
    (fun m β n => S.balGen_balancing hbP hbQ γ x m β n)
  exact ⟨fun p => φ.app p, fun f => φ.hom.naturality f, hφ⟩

end RightBracketingLift

namespace RightBracketingLift

variable (S : RightBracketingLift bP bQ bY)
  (ι : ∀ (γ : C) (x : K) (p : P), (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p)

omit [BimoduleCategory B C N] in
/-- Isomorphisms `G x (p ⊙ᵣ γ) ≅ G (γ ⊙ₗ x) p`, natural in `p`, with the prescribed values at
the objects `bP (m, n)` are natural in `x`. -/
theorem bal_naturality_left (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
      (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
    (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
      (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)
    (γ : C) {x x' : K} (h : x ⟶ x') (p : P) :
    (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom =
      (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj γ ⋙ S.G.obj x) (H' := S.G.obj (γ ⊙ₗ x'))
    ((hPr γ).comp (S.isRightExactLinear x)) (S.isRightExactLinear _)
    (a := fun p => (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom)
    (b := fun p => (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p) (fun {p p'} f => ?_)
    (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 := (S.G.map h).naturality (f ⊵ᵣ γ)
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.map h).app (p' ⊙ᵣ γ) ≫ (ι γ x' p').hom =
      ((S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% h1, hnat, Category.assoc]
  · have h1 := (S.G.map (γ ⊴ₗ h)).naturality f
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (γ ⊴ₗ h)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% (hnat γ x f), h1, Category.assoc]
  · have h1 := (S.G.map h).naturality (μᵣ (bP.functor.obj m) n γ)
    have h2 := S.φ_naturality_left h m (n ⊙ᵣ γ)
    have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_right n γ h)
    have h4 := S.φ_inv_naturality_left (γ ⊴ₗ h) m n
    simp only [Functor.map_comp] at h3
    change (S.G.map h).app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
        (ι γ x' ((bP.functor.obj m).obj n)).hom =
      (ι γ x ((bP.functor.obj m).obj n)).hom ≫
        (S.G.map (γ ⊴ₗ h)).app ((bP.functor.obj m).obj n)
    rw [hι, hι, balGen_hom, balGen_hom]
    simp only [Category.assoc]
    rw [← reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- Isomorphisms `G x (p ⊙ᵣ γ) ≅ G (γ ⊙ₗ x) p`, natural in `p`, with the prescribed values at
the objects `bP (m, n)` are natural in `γ`. -/
theorem bal_naturality_middle (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
      (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
    (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
      (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)
    {γ γ' : C} (g : γ ⟶ γ') (x : K) (p : P) :
    (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom =
      (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj γ ⋙ S.G.obj x) (H' := S.G.obj (γ' ⊙ₗ x))
    ((hPr γ).comp (S.isRightExactLinear x)) (S.isRightExactLinear _)
    (a := fun p => (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom)
    (b := fun p => (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p) (fun {p p'} f => ?_)
    (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 := congrArg (S.G.obj x).map (MonoidalRightAction.action_exchange f g)
    simp only [Functor.map_comp] at h1
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.obj x).map (p' ⊴ᵣ g) ≫ (ι γ' x p').hom =
      ((S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [← reassoc_of% h1, hnat, Category.assoc]
  · have h1 := (S.G.map (g ⊵ₗ x)).naturality f
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (g ⊵ₗ x)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat γ x f), h1, Category.assoc]
  · have h1 := congrArg (S.G.obj x).map (μᵣ_naturality_right (bP.functor.obj m) n g)
    have h2 := S.φ_naturality_right x m (n ⊴ᵣ g)
    have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_middle n g x)
    have h4 := S.φ_inv_naturality_left (g ⊵ₗ x) m n
    simp only [Functor.map_comp] at h1 h3
    change (S.G.obj x).map ((bP.functor.obj m).obj n ⊴ᵣ g) ≫
        (ι γ' x ((bP.functor.obj m).obj n)).hom =
      (ι γ x ((bP.functor.obj m).obj n)).hom ≫
        (S.G.map (g ⊵ₗ x)).app ((bP.functor.obj m).obj n)
    rw [hι, hι, balGen_hom, balGen_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- Isomorphisms `G x (p ⊙ᵣ γ) ≅ G (γ ⊙ₗ x) p`, natural in `p`, with the prescribed values at
the objects `bP (m, n)` satisfy the pentagon of a balancing. -/
theorem bal_pentagon (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
      (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
    (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
      (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)
    (γ γ' : C) (x : K) (p : P) :
    (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom =
      (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj (γ ⊗ γ') ⋙ S.G.obj x)
    (H' := S.G.obj (γ ⊙ₗ γ' ⊙ₗ x))
    ((hPr (γ ⊗ γ')).comp (S.isRightExactLinear x)) (S.isRightExactLinear _)
    (a := fun p => (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫
      (ι γ (γ' ⊙ₗ x) p).hom)
    (b := fun p => (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p) (fun {p p'} f => ?_)
    (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 : f ⊵ᵣ (γ ⊗ γ') ≫ (αᵣ p' γ γ').hom = (αᵣ p γ γ').hom ≫ (f ⊵ᵣ γ) ⊵ᵣ γ' := by
      rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 := congrArg (S.G.obj x).map h1
    simp only [Functor.map_comp] at h2
    change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (S.G.obj x).map (αᵣ p' γ γ').hom ≫
        (ι γ' x (p' ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p').hom =
      ((S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% h2, reassoc_of% (hnat γ' x (f ⊵ᵣ γ)), hnat γ (γ' ⊙ₗ x) f]
    simp only [Category.assoc]
  · have h1 := (S.G.map (αₗ γ γ' x).hom).naturality f
    change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (ι (γ ⊗ γ') x p').hom ≫
        (S.G.map (αₗ γ γ' x).hom).app p' =
      ((ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat (γ ⊗ γ') x f), h1, Category.assoc]
  · -- the balancing at `bP (m, n) ⊙ᵣ γ`, through the lineator of `bP`
    have e1 : (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom =
        (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ ⊵ᵣ γ') ≫ (S.balGen γ' x m (n ⊙ᵣ γ)).hom ≫
          (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) := by
      have h := hnat γ' x (μᵣ (bP.functor.obj m) n γ)
      rw [hι] at h
      rw [reassoc_of% h, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have h1 := congrArg (S.G.obj x).map (μᵣ_associativity (bP.functor.obj m) n γ γ')
    have h2 := S.φ_naturality_right x m (αᵣ n γ γ').hom
    have h3 := congrArg (bY.functor.obj m).map (bQ.pentagon n γ γ' x)
    have h4 := S.φ_inv_naturality_left (αₗ γ γ' x).hom m n
    have h5 : (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) ≫
        (S.G.obj (γ' ⊙ₗ x)).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
    simp only [Functor.map_comp] at h1 h3
    change (S.G.obj x).map (αᵣ ((bP.functor.obj m).obj n) γ γ').hom ≫
        (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom ≫
          (ι γ (γ' ⊙ₗ x) ((bP.functor.obj m).obj n)).hom =
      (ι (γ ⊗ γ') x ((bP.functor.obj m).obj n)).hom ≫
        (S.G.map (αₗ γ γ' x).hom).app ((bP.functor.obj m).obj n)
    rw [e1, hι, hι, balGen_hom, balGen_hom, balGen_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h5, Iso.inv_hom_id_assoc, ← reassoc_of% h1, reassoc_of% h2,
      reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- Isomorphisms `G x (p ⊙ᵣ γ) ≅ G (γ ⊙ₗ x) p`, natural in `p`, with the prescribed values at
the objects `bP (m, n)` satisfy the triangle of a balancing. -/
theorem bal_triangle (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
      (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
    (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
      (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)
    (x : K) (p : P) :
    (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p = (S.G.obj x).map (ρᵣ p).hom := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj (𝟙_ C) ⋙ S.G.obj x) (H' := S.G.obj x)
    ((hPr (𝟙_ C)).comp (S.isRightExactLinear x)) (S.isRightExactLinear _)
    (a := fun p => (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p)
    (b := fun p => (S.G.obj x).map (ρᵣ p).hom) (fun {p p'} f => ?_)
    (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 := (S.G.map (λₗ[C] x).hom).naturality f
    change (S.G.obj x).map (f ⊵ᵣ (𝟙_ C)) ≫ (ι (𝟙_ C) x p').hom ≫
        (S.G.map (λₗ[C] x).hom).app p' =
      ((ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p) ≫ (S.G.obj x).map f
    rw [reassoc_of% (hnat (𝟙_ C) x f), h1, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ (𝟙_ C)) ≫ (S.G.obj x).map (ρᵣ p').hom =
      (S.G.obj x).map (ρᵣ p).hom ≫ (S.G.obj x).map f
    rw [← Functor.map_comp, ← Functor.map_comp,
      MonoidalRightAction.actionUnitIso_hom_naturality]
  · have h1 := congrArg (S.G.obj x).map (μᵣ_unitality (C := C) (bP.functor.obj m) n)
    have h2 := S.φ_naturality_right x m (ρᵣ[C] n).hom
    have h3 := congrArg (bY.functor.obj m).map (bQ.triangle n x)
    have h4 := S.φ_inv_naturality_left (λₗ[C] x).hom m n
    simp only [Functor.map_comp] at h1 h3
    change (ι (𝟙_ C) x ((bP.functor.obj m).obj n)).hom ≫
        (S.G.map (λₗ[C] x).hom).app ((bP.functor.obj m).obj n) =
      (S.G.obj x).map (ρᵣ ((bP.functor.obj m).obj n)).hom
    rw [hι, balGen_hom, h1]
    simp only [Category.assoc]
    rw [← h4, reassoc_of% h3, ← reassoc_of% h2, Iso.hom_inv_id, Category.comp_id]

end RightBracketingLift

/-- Existence of the re-bracketing functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)`. Let `bP : M × N → P`
be a relative Deligne tensor product over `B` whose objects are quotients of the objects
`bP (m, n)`, and let `bQ : N × K → Q` and `bY : M × Q → Y` be balanced functors, over `C` and
over `B`, where `bP` and `bQ` are balanced functors of bimodule categories. Then there is a
`C`-balanced functor `R : P × K → Y` with isomorphisms
`R (bP (m, n), x) ≅ bY (m, bQ (n, x))` that are natural in the three variables and
compatible with the balancings over `B` and over `C`. -/
theorem exists_isRightBracketing (hP : IsRelativeDeligneProduct k bP)
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (bP.functor.obj m).obj n ⟶ p), Epi π)
    (hK : ∃ a : Abelian K, a.toPreadditive = ‹Preadditive K›)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k C P K Y)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)),
      IsRightBracketing bP bQ bY R ψ := by
  obtain ⟨S⟩ := hP.nonempty_rightBracketingLift (bY := bY) hY hbQ
  choose ι hnat hι using fun γ x => S.exists_balIso hP hY hPr hbP hbQ γ x
  let R : BalancedFunctor k C P K Y :=
    { functor := S.G.flip
      isRightExactBilinear :=
        ⟨fun p => S.isRightExactLinear_flip_obj hP hgen hK hY p, fun x => S.isRightExactLinear x⟩
      balancing := fun p γ x => ι γ x p
      balancing_naturality := fun {p p' γ γ' x x'} f g h => by
        have h1 := S.bal_naturality_left ι hP hY hPr hnat hι γ' h p'
        have h2 := S.bal_naturality_middle ι hP hY hPr hnat hι g x p'
        have h3 := hnat γ x f
        change (S.G.obj x).map (f ⊙ᵣₘ g) ≫ (S.G.map h).app (p' ⊙ᵣ γ') ≫ (ι γ' x' p').hom =
          (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f ≫ (S.G.map (g ⊙ₗₘ h)).app p'
        rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, h1,
          reassoc_of% h2, reassoc_of% h3]
      pentagon := fun p γ γ' x => S.bal_pentagon ι hP hY hPr hnat hι γ γ' x p
      triangle := fun p x => S.bal_triangle ι hP hY hPr hnat hι x p }
  refine ⟨R, fun m n x => S.φ x m n, fun f n x => S.φ_naturality_middle x f n,
    fun m _ _ g x => S.φ_naturality_right x m g, fun m n _ _ h => S.φ_naturality_left h m n,
    fun m β n x => ?_, fun m n γ x => ?_⟩
  · have h1 := S.φ_balancing x m β n
    have h2 : (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ, CategoryTheory.Functor.map_id]
    change (S.G.obj x).map (bP.balancing m β n).hom ≫ (S.φ x m (β ⊙ₗ n)).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (S.φ x (m ⊙ᵣ β) n).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom
    rw [reassoc_of% h1, h2]
    exact congrArg (fun t => (S.φ x (m ⊙ᵣ β) n).hom ≫ t) (Category.comp_id _)
  · have h1 : (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
    change (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (ι γ x ((bP.functor.obj m).obj n)).hom ≫ (S.φ (γ ⊙ₗ x) m n).hom =
      (S.φ x m (n ⊙ᵣ γ)).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom
    rw [hι, RightBracketingLift.balGen_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end Lift

end TensorCat
