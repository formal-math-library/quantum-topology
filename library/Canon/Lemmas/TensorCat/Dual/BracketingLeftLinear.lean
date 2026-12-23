/-
Left linear structures on the re-bracketing functor of a triple relative Deligne tensor
product.
-/
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Left lineators of the re-bracketing functor

Let `bP : M × N → P` and `bY : M × Q → Y` be balanced over `B` and `bQ : N × K → Q` balanced
over `C`, and let `R : P × K → Y` with isomorphisms `ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))`
be a re-bracketing functor (`TensorCat.IsRightBracketing`). When `M`, `P` and `Y` carry left
actions of `A` with which `bP` and `bY` are balanced functors of bimodule categories, and `bP`
is a relative Deligne tensor product, the functors `R (-, x) : P ⥤ Y` carry left `A`-linear
structures whose lineators at the objects `bP (m, n)` are those of `bP` and of `bY`, conjugated
by `ψ`.

For a fixed `x` this is the construction of the left lineators of the functor induced on a
relative Deligne tensor product by a balanced functor, here the functor
`(m, n) ↦ bY (m, bQ (n, x))`. This functor has no right action to commute with, so the
construction is done for a target with a left action only.

## Main definitions and results

* `TensorCat.BalancedFunctor.restrictRight`: the balanced functor `(m, n) ↦ F (m, G n)`, for a
  balanced functor `F` and a functor `G` that commutes with the left actions.
* `TensorCat.IsRelativeDeligneProduct.exists_leftLinear_of_isBalancedComparison`: a right
  exact linear functor `H₀` out of a relative Deligne tensor product `b : M × N → P` of
  bimodule categories, with a comparison `H₀ (b (m, n)) ≅ S (m, n)` to a balanced functor `S`
  whose functors `S (-, n)` are left linear, is left linear.
* `TensorCat.IsRightBracketing.exists_leftLinear`: the left linear structures on the functors
  `R (-, x)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison pureLeftLineator pureLeftLineator_hom
  pureLeftLineator_naturality_left μₗ_naturality_snd μₗ_balancing)

universe w v u

section RestrictRight

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction B Q]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]

omit [Preadditive N] [Linear k N] in
attribute [local instance] rightLinearId in
/-- The balancing of a balanced functor `F` restricted along the identity functor of the
first variable and a functor `G` of the second variable is the balancing of `F` followed by
the lineator of `G`. -/
private theorem BalancedFunctor.restrictBalancing_id_hom (F : BalancedFunctor k B M Q Y)
    (G : N ⥤ Q) [G.LeftLinear B] (m : M) (β : B) (n : N) :
    (F.restrictBalancing (𝟭 M) G m β n).hom =
      (F.balancing m β (G.obj n)).hom ≫ (F.functor.obj m).map (μₗ G β n) := by
  change (F.functor.map (𝟙 (m ⊙ᵣ β))).app (G.obj n) ≫ (F.balancing m β (G.obj n)).hom ≫
    (F.functor.obj m).map (μₗ G β n) = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

attribute [local instance] rightLinearId in
/-- The restriction of a balanced functor `F` on `M × Q` along a right exact linear functor
`G : N ⥤ Q` that commutes with the left actions: the functor `(m, n) ↦ F (m, G n)` on
`M × N`, balanced by `F (m ⊙ᵣ β, G n) ≅ F (m, β ⊙ₗ G n) ≅ F (m, G (β ⊙ₗ n))`, the balancing of
`F` followed by the lineator of `G`. -/
noncomputable def BalancedFunctor.restrictRight (F : BalancedFunctor k B M Q Y) (G : N ⥤ Q)
    [G.LeftLinear B] (hG : IsRightExactLinear k G) : BalancedFunctor k B M N Y where
  functor := F.functor ⋙ (Functor.whiskeringLeft N Q Y).obj G
  isRightExactBilinear :=
    ⟨fun m => hG.comp (F.isRightExactBilinear.1 m), fun n => F.isRightExactBilinear.2 (G.obj n)⟩
  balancing m β n :=
    F.balancing m β (G.obj n) ≪≫ (F.functor.obj m).mapIso (Functor.LeftLinear.μₗIso G β n)
  balancing_naturality f g h := by
    have h0 := F.restrictBalancing_naturality (𝟭 M) G f g h
    rw [F.restrictBalancing_id_hom, F.restrictBalancing_id_hom] at h0
    exact h0
  pentagon m β β' n := by
    have h0 := F.restrictBalancing_pentagon (𝟭 M) G m β β' n
    rw [F.restrictBalancing_id_hom, F.restrictBalancing_id_hom, F.restrictBalancing_id_hom]
      at h0
    exact h0
  triangle m n := by
    have h0 := F.restrictBalancing_triangle (𝟭 M) G m n
    rw [F.restrictBalancing_id_hom] at h0
    exact h0

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [MonoidalLeftAction A M]
  [MonoidalLeftAction A Y]

/-- In the restriction of a balanced functor `F` along a functor `G` of the second variable,
the functors `m ↦ F (m, G n)` commute with the left actions as those of `F` do. -/
instance BalancedFunctor.restrictRight_leftLinear (F : BalancedFunctor k B M Q Y)
    [∀ q : Q, Functor.LeftLinear (F.functor.flip.obj q) A] (G : N ⥤ Q) [G.LeftLinear B]
    (hG : IsRightExactLinear k G) (n : N) :
    Functor.LeftLinear ((F.restrictRight G hG).functor.flip.obj n) A :=
  inferInstanceAs (Functor.LeftLinear (F.functor.flip.obj (G.obj n)) A)

/-- In the restriction of a balanced functor `F` along a functor `G` of the second variable,
the left lineators of the functors `m ↦ F (m, G n)` commute with the balancing up to the
middle associator, when those of `F` do and are natural in the second variable. -/
theorem BalancedFunctor.restrictRight_balancing_δₗ [BimoduleCategory A B M]
    (F : BalancedFunctor k B M Q Y) [∀ q : Q, Functor.LeftLinear (F.functor.flip.obj q) A]
    (G : N ⥤ Q) [G.LeftLinear B] (hG : IsRightExactLinear k G)
    (h₁ : ∀ (a : A) (m : M) {q q' : Q} (g : q ⟶ q'),
      (F.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (F.functor.flip.obj q') a m =
        δₗ (F.functor.flip.obj q) a m ≫ a ⊴ₗ (F.functor.obj m).map g)
    (h₂ : ∀ (a : A) (m : M) (β : B) (q : Q),
      (F.balancing (a ⊙ₗ m) β q).hom ≫ δₗ (F.functor.flip.obj (β ⊙ₗ q)) a m =
        (F.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app q ≫
          δₗ (F.functor.flip.obj q) a (m ⊙ᵣ β) ≫ a ⊴ₗ (F.balancing m β q).hom)
    (a : A) (m : M) (β : B) (n : N) :
    ((F.restrictRight G hG).balancing (a ⊙ₗ m) β n).hom ≫
        δₗ ((F.restrictRight G hG).functor.flip.obj (β ⊙ₗ n)) a m =
      ((F.restrictRight G hG).functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        δₗ ((F.restrictRight G hG).functor.flip.obj n) a (m ⊙ᵣ β) ≫
          a ⊴ₗ ((F.restrictRight G hG).balancing m β n).hom := by
  have h3 := h₁ a m (μₗ G β n)
  have h4 := h₂ a m β (G.obj n)
  change ((F.balancing (a ⊙ₗ m) β (G.obj n)).hom ≫ (F.functor.obj (a ⊙ₗ m)).map (μₗ G β n)) ≫
      δₗ (F.functor.flip.obj (G.obj (β ⊙ₗ n))) a m =
    (F.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app (G.obj n) ≫
      δₗ (F.functor.flip.obj (G.obj n)) a (m ⊙ᵣ β) ≫
        a ⊴ₗ ((F.balancing m β (G.obj n)).hom ≫ (F.functor.obj m).map (μₗ G β n))
  rw [Category.assoc, h3, reassoc_of% h4, MonoidalLeftAction.actionHomRight_comp]

end RestrictRight

section OneSided

variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {S : BalancedFunctor k B M N P'} [∀ n : N, Functor.LeftLinear (S.functor.flip.obj n) A]
  {H₀ : P ⥤ P'}
  {e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (S.functor.obj m).obj n}

/-- The left lineators that a comparison `e m n : H₀ (b (m, n)) ≅ S (m, n)` prescribes at the
objects `b (m, n)` are natural in the second variable, when the left lineators of `S` are. -/
theorem pureLeftLineator_naturality_right_of_left (hb : b.IsBimoduleBalanced A C)
    (hS : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (S.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (S.functor.flip.obj n') a m =
        δₗ (S.functor.flip.obj n) a m ≫ a ⊴ₗ (S.functor.obj m).map g)
    (he : IsBalancedComparison b S H₀ e) (a : A) (m : M) {n n' : N} (g : n ⟶ n') :
    H₀.map (a ⊴ₗ (b.functor.obj m).map g) ≫ (pureLeftLineator e a m n').hom =
      (pureLeftLineator e a m n).hom ≫ (a ⊴ₗ H₀.map ((b.functor.obj m).map g)) := by
  have h1 := congrArg H₀.map (μₗ_naturality_snd hb a m g)
  have h2 := he.2.1 (a ⊙ₗ m) g
  have h3 := hS a m g
  have h4 : (a ⊴ₗ (S.functor.obj m).map g) ≫ (a ⊴ₗ (e m n').inv) =
      (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ H₀.map ((b.functor.obj m).map g)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      he.inv_naturality_right m g]
  simp only [Functor.map_comp] at h1
  rw [pureLeftLineator_hom, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The left lineators that a comparison `e m n : H₀ (b (m, n)) ≅ S (m, n)` prescribes at the
objects `b (m, n)` commute with the balancing of `b`, when the left lineators of `S` commute
with the balancing of `S` up to the middle associator. -/
theorem pureLeftLineator_balancing_of_left (hb : b.IsBimoduleBalanced A C)
    (hS : ∀ (a : A) (m : M) (β : B) (n : N),
      (S.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (S.functor.flip.obj (β ⊙ₗ n)) a m =
        (S.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (S.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (S.balancing m β n).hom)
    (he : IsBalancedComparison b S H₀ e) (a : A) (m : M) (β : B) (n : N) :
    H₀.map (a ⊴ₗ (b.balancing m β n).hom) ≫ (pureLeftLineator e a m (β ⊙ₗ n)).hom =
      (pureLeftLineator e a (m ⊙ᵣ β) n).hom ≫ (a ⊴ₗ H₀.map (b.balancing m β n).hom) := by
  have h1 := congrArg H₀.map (μₗ_balancing hb a m β n)
  have h2 := he.2.2 (a ⊙ₗ m) β n
  have h3 := he.1 (BimoduleCategory.middleAssocIso a m β).inv n
  have h4 := hS a m β n
  have h5 : (S.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
      (S.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h6 : (a ⊴ₗ (S.balancing m β n).hom) ≫ (a ⊴ₗ (e m (β ⊙ₗ n)).inv) =
      (a ⊴ₗ (e (m ⊙ᵣ β) n).inv) ≫ (a ⊴ₗ H₀.map (b.balancing m β n).hom) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      he.inv_balancing m β n]
  simp only [Functor.map_comp] at h1
  rw [pureLeftLineator_hom, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [← reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, h6]

/-- Let `b : M × N → P` be a relative Deligne tensor product that is a balanced functor of
bimodule categories, and let `S : M × N → P'` be a balanced functor into an abelian category
with a left action, whose functors `S (-, n)` are left linear, with lineators that are
natural in `n` and commute with the balancing up to the middle associator of `M`. A right
exact linear functor `H₀ : P ⥤ P'` with a comparison `e m n : H₀ (b (m, n)) ≅ S (m, n)`
carries a left linear structure whose lineators at the objects `b (m, n)` are those of `b`
and of `S`, conjugated by `e`. The left actions on `P` and `P'` are assumed right exact and
linear in the object acted on. -/
theorem IsRelativeDeligneProduct.exists_leftLinear_of_isBalancedComparison
    (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hb : b.IsBimoduleBalanced A C)
    (hS₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (S.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (S.functor.flip.obj n') a m =
        δₗ (S.functor.flip.obj n) a m ≫ a ⊴ₗ (S.functor.obj m).map g)
    (hS₂ : ∀ (a : A) (m : M) (β : B) (n : N),
      (S.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (S.functor.flip.obj (β ⊙ₗ n)) a m =
        (S.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (S.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (S.balancing m β n).hom)
    (hH : IsRightExactLinear k H₀)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b S H₀ e) :
    ∃ _ : Functor.LeftLinear H₀ A, ∀ (a : A) (m : M) (n : N),
      H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ δₗ H₀ a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ (e m n).hom) =
        (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m := by
  have key : ∀ a : A, ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'),
        H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
      ∀ (m : M) (n : N),
        (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
    intro a
    obtain ⟨φ, hφ⟩ := hU.exists_iso hL ((hPl a).comp hH) (hH.comp (hP'l a))
      (fun m n => pureLeftLineator e a m n)
      (fun {m m' n n'} f g => by
        change H₀.map (a ⊴ₗ ((b.functor.map f).app n ≫ (b.functor.obj m').map g)) ≫
            (pureLeftLineator e a m' n').hom =
          (pureLeftLineator e a m n).hom ≫
            (a ⊴ₗ H₀.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
        rw [MonoidalLeftAction.actionHomRight_comp, H₀.map_comp, Category.assoc,
          pureLeftLineator_naturality_right_of_left hb hS₁ he a m' g,
          reassoc_of% (pureLeftLineator_naturality_left he a f n), H₀.map_comp,
          MonoidalLeftAction.actionHomRight_comp])
      (fun m β n => pureLeftLineator_balancing_of_left hb hS₂ he a m β n)
    exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩
  choose tl htl hpl using key
  refine ⟨leftLinearOfLineator H₀ tl
    (fun {a a'} f q => leftLineator_naturality_obj he f
      (hU.detectsNatTrans hL ((hPl a).comp hH) (hH.comp (hP'l a')))
      (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a') q)
    (fun a _ _ g => htl a g)
    (fun a a' q => leftLineator_associativity he a a'
      (hU.detectsNatTrans hL ((hPl (a ⊗ a')).comp hH) (hH.comp ((hP'l a').comp (hP'l a))))
      (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a')
      (fun q => (tl (a ⊗ a') q).hom) (htl (a ⊗ a')) (hpl (a ⊗ a')) q)
    (fun q => leftLineator_unitality he
      (hU.detectsNatTrans hL ((hPl (𝟙_ A)).comp hH) hH) (fun q => (tl (𝟙_ A) q).hom)
      (htl (𝟙_ A)) (hpl (𝟙_ A)) q), fun a m n => ?_⟩
  have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
      𝟙 _ := by
    rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
  have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id]
  change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
    (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m
  rw [hpl a m n, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2]
  exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end OneSided

section Bracketing

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- **Left lineators of the re-bracketing functor.** Let `R : P × K → Y` with
`ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` be a re-bracketing functor, where `bP` is a
relative Deligne tensor product and `bP`, `bY` are balanced functors of bimodule categories
for the left actions of `A`, and `Y` is abelian. Then the functors `R (-, x) : P ⥤ Y` carry
left `A`-linear structures whose lineators at the objects `bP (m, n)` are the lineators of
`bP` and of `bY`, conjugated by `ψ`. The left actions of `A` on `P` and `Y` are assumed right
exact and linear in the object acted on. -/
theorem IsRightBracketing.exists_leftLinear (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbP : bP.IsBimoduleBalanced A C) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a)) :
    ∃ (_ : ∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A),
      ∀ (α : A) (m : M) (n : N) (x : K),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
  have key : ∀ x : K, ∃ _ : Functor.LeftLinear (R.functor.flip.obj x) A,
      ∀ (α : A) (m : M) (n : N),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫
            δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
    intro x
    have he : IsBalancedComparison bP
        (bY.restrictRight (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x))
        (R.functor.flip.obj x) (fun m n => ψ m n x) :=
      ⟨fun f n => hψ.1 f n x, fun m _ _ g => hψ.2.1 m g x, fun m β n =>
        ((Iso.comp_inv_eq ((bY.functor.obj m).mapIso
          (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n))).1
            ((Category.assoc _ _ _).trans (hψ.2.2.2.1 m β n x))).trans (Category.assoc _ _ _)⟩
    exact hP.exists_leftLinear_of_isBalancedComparison hY hbP
      (fun a m _ _ g => hbY.1 a m ((bQ.functor.flip.obj x).map g))
      (bY.restrictRight_balancing_δₗ (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x)
        (fun a m _ _ g => hbY.1 a m g) (fun a m β q => hbY.2.2.2.1 a m β q))
      (R.isRightExactBilinear.2 x) hPl hYl he
  choose ll hll using key
  exact ⟨ll, fun α m n x => hll x α m n⟩

end Bracketing

end TensorCat
