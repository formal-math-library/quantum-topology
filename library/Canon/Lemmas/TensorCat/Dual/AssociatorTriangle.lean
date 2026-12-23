/-
The triangle of the associator and the unit laws of the relative Deligne tensor product.
-/
import Canon.Lemmas.PrTensor.InducedFunctorOneSided
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.Dual.AssociatorComp
import Canon.TensorCat.TC.Adjunction

/-!
# The triangle

For bimodule categories `M` from `A` to `B` and `N` from `B` to `C` the unit laws identify both
`(M ⊠ B) ⊠ N` and `M ⊠ (B ⊠ N)` with `M ⊠ N`.

* `TensorCat.IsInducedFunctorIso.isAssociatorIso_rightUnit`: the identification of
  `(M ⊠ B) ⊠ N` with `M ⊠ N` is of associator type for the action of `B` on `N`.
* `TensorCat.FinBimodCat.Composite.IsAssociator.triangle`: the associator followed by the left
  unit law is isomorphic to the right unit law.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section RightUnit

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {preB : Preadditive B} {linB : Linear k B}
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction B P] [BimoduleCategory A B P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction C X] [BimoduleCategory A C X]
variable {O : Type u} [Category.{v} O] [Preadditive O] [Linear k O]
  [MonoidalLeftAction A O] [MonoidalRightAction C O] [BimoduleCategory A C O]
variable {bP : BalancedFunctor k B M B P}
  {leftP : ∀ c : B, Functor.LeftLinear (bP.functor.flip.obj c) A}
  {rightP : ∀ m : M, Functor.RightLinear (bP.functor.obj m) B}
  {bX : BalancedFunctor k B P N X}
  [∀ x : N, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) C]
  {bO : BalancedFunctor k B M N O}
  [∀ x : N, Functor.LeftLinear (bO.functor.flip.obj x) A]
  [∀ m : M, Functor.RightLinear (bO.functor.obj m) C]

/-- When `r` is the right unit law of `M`, the functor induced by `r` and the identity of `N` is
of associator type for the left action of `B` on `N`, through the balancing of `M` and `N`. -/
theorem IsInducedFunctorIso.isAssociatorIso_rightUnit
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    (hO : bO.IsBimoduleBalanced A C) {r : BimoduleFunctor k A B P M}
    {ε : ∀ (m : M) (c : B), r.toFunctor.obj ((bP.functor.obj m).obj c) ≅ m ⊙ᵣ c}
    (hε : IsInducedFunctorIso bP (BalancedFunctor.ofRightAction k B M hM)
      (BimoduleFunctor.id k A B M) (BimoduleFunctor.id k B B B) r ε)
    {h : BimoduleFunctor k A C X O}
    {η : ∀ (p : P) (x : N), h.toFunctor.obj ((bX.functor.obj p).obj x) ≅
      (bO.functor.obj (r.toFunctor.obj p)).obj x}
    (hη : IsInducedFunctorIso bX bO r (BimoduleFunctor.id k B C N) h η) :
    IsAssociatorIso bP bX (BalancedFunctor.ofLeftAction k B N hN) bO h
      (fun m c x => η ((bP.functor.obj m).obj c) x ≪≫ (bO.functor.mapIso (ε m c)).app x ≪≫
        bO.balancing m c x) := by
  obtain ⟨εnat, εB, εl, εr⟩ := hε
  obtain ⟨ηnat, ηB, ηl, ηr⟩ := hη
  have εnat' : ∀ {m m' : M} {c c' : B} (f : m ⟶ m') (g : c ⟶ c'),
      r.toFunctor.map ((bP.functor.map f).app c ≫ (bP.functor.obj m').map g) ≫
          (ε m' c').hom =
        (ε m c).hom ≫ f ⊵ᵣ c ≫ m' ⊴ᵣ g :=
    fun f g => εnat f g
  have εB' : ∀ (m : M) (β c : B),
      r.toFunctor.map (bP.balancing m β c).hom ≫ (ε m (β ⊗ c)).hom =
        (ε (m ⊙ᵣ β) c).hom ≫ (αᵣ m β c).inv := by
    intro m β c
    have h : r.toFunctor.map (bP.balancing m β c).hom ≫ (ε m (β ⊗ c)).hom ≫
          m ⊴ᵣ 𝟙 (β ⊗ c) =
        (ε (m ⊙ᵣ β) c).hom ≫ 𝟙 (m ⊙ᵣ β) ⊵ᵣ c ≫ (αᵣ m β c).inv :=
      εB m β c
    simpa using h
  have εl' : ∀ (α : A) (m : M) (c : B),
      r.toFunctor.map (δₗ (bP.functor.flip.obj c) α m) ≫
          δₗ r.toFunctor α ((bP.functor.obj m).obj c) ≫ (α ⊴ₗ (ε m c).hom) =
        (ε (α ⊙ₗ m) c).hom ≫ (BimoduleCategory.middleAssocIso α m c).hom := by
    intro α m c
    have h : r.toFunctor.map (δₗ (bP.functor.flip.obj c) α m) ≫
          δₗ r.toFunctor α ((bP.functor.obj m).obj c) ≫ (α ⊴ₗ (ε m c).hom) =
        (ε (α ⊙ₗ m) c).hom ≫ 𝟙 (α ⊙ₗ m) ⊵ᵣ c ≫
          (BimoduleCategory.middleAssocIso α m c).hom :=
      εl α m c
    simpa using h
  have εr' : ∀ (m : M) (c γ : B),
      r.toFunctor.map (δᵣ (bP.functor.obj m) c γ) ≫
          δᵣ r.toFunctor ((bP.functor.obj m).obj c) γ ≫ ((ε m c).hom ⊵ᵣ γ) =
        (ε m (c ⊗ γ)).hom ≫ (αᵣ m c γ).hom := by
    intro m c γ
    have h : r.toFunctor.map (δᵣ (bP.functor.obj m) c γ) ≫
          δᵣ r.toFunctor ((bP.functor.obj m).obj c) γ ≫ ((ε m c).hom ⊵ᵣ γ) =
        (ε m (c ⊗ γ)).hom ≫ m ⊴ᵣ 𝟙 (c ⊗ γ) ≫ (αᵣ m c γ).hom :=
      εr m c γ
    simpa using h
  have η₁ : ∀ {p p' : P} (f : p ⟶ p') (x : N),
      h.toFunctor.map ((bX.functor.map f).app x) ≫ (η p' x).hom =
        (η p x).hom ≫ (bO.functor.map (r.toFunctor.map f)).app x :=
    fun f x => by simpa using ηnat f (𝟙 x)
  have η₂ : ∀ (p : P) {x x' : N} (u : x ⟶ x'),
      h.toFunctor.map ((bX.functor.obj p).map u) ≫ (η p x').hom =
        (η p x).hom ≫ (bO.functor.obj (r.toFunctor.obj p)).map u :=
    fun p _ _ u => by simpa using ηnat (𝟙 p) u
  have ηB' : ∀ (p : P) (γ : B) (x : N),
      h.toFunctor.map (bX.balancing p γ x).hom ≫ (η p (γ ⊙ₗ x)).hom =
        (η (p ⊙ᵣ γ) x).hom ≫ (bO.functor.map (δᵣ r.toFunctor p γ)).app x ≫
          (bO.balancing (r.toFunctor.obj p) γ x).hom :=
    fun p γ x => by simpa using ηB p γ x
  have ηr' : ∀ (p : P) (x : N) (d : C),
      h.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
          δᵣ h.toFunctor ((bX.functor.obj p).obj x) d ≫ ((η p x).hom ⊵ᵣ d) =
        (η p (x ⊙ᵣ d)).hom ≫ δᵣ (bO.functor.obj (r.toFunctor.obj p)) x d :=
    fun p x d => by simpa using ηr p x d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m m' c c' x x' f g u
    have hbn : (bO.functor.map (f ⊵ᵣ c ≫ m' ⊴ᵣ g)).app x ≫
          (bO.functor.obj (m' ⊙ᵣ c')).map u ≫ (bO.balancing m' c' x').hom =
        (bO.balancing m c x).hom ≫ (bO.functor.map f).app (c ⊙ₗ x) ≫
          (bO.functor.obj m').map (g ⊵ₗ x ≫ c' ⊴ₗ u) := by
      rw [← MonoidalRightAction.actionHom_def, ← MonoidalLeftAction.actionHom_def]
      exact bO.balancing_naturality f g u
    change h.toFunctor.map ((bX.functor.map _).app x ≫ (bX.functor.obj _).map u) ≫
        (η ((bP.functor.obj m').obj c') x').hom ≫ (bO.functor.map (ε m' c').hom).app x' ≫
          (bO.balancing m' c' x').hom =
      ((η ((bP.functor.obj m).obj c) x).hom ≫ (bO.functor.map (ε m c).hom).app x ≫
          (bO.balancing m c x).hom) ≫ (bO.functor.map f).app (c ⊙ₗ x) ≫
        (bO.functor.obj m').map (g ⊵ₗ x ≫ c' ⊴ₗ u)
    rw [h.toFunctor.map_comp, Category.assoc, reassoc_of% η₂, reassoc_of% η₁,
      (bO.functor.map (ε m' c').hom).naturality_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, εnat', Functor.map_comp, NatTrans.comp_app, Category.assoc, hbn]
    simp only [Category.assoc]
  · intro m β c x
    have hp : h.toFunctor.map ((bX.functor.map (bP.balancing m β c).hom).app x) ≫
          (η ((bP.functor.obj m).obj (β ⊗ c)) x).hom =
        (η ((bP.functor.obj (m ⊙ᵣ β)).obj c) x).hom ≫
          (bO.functor.map (r.toFunctor.map (bP.balancing m β c).hom)).app x :=
      η₁ _ x
    change h.toFunctor.map ((bX.functor.map (bP.balancing m β c).hom).app x) ≫
        ((η ((bP.functor.obj m).obj (β ⊗ c)) x).hom ≫
          (bO.functor.map (ε m (β ⊗ c)).hom).app x ≫ (bO.balancing m (β ⊗ c) x).hom) ≫
          (bO.functor.obj m).map (αₗ β c x).hom =
      ((η ((bP.functor.obj (m ⊙ᵣ β)).obj c) x).hom ≫
          (bO.functor.map (ε (m ⊙ᵣ β) c).hom).app x ≫ (bO.balancing (m ⊙ᵣ β) c x).hom) ≫
        (bO.balancing m β (c ⊙ₗ x)).hom
    simp only [Category.assoc]
    rw [← bO.pentagon m β c x, reassoc_of% hp, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      εB', ← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · intro m c γ x
    have hbn : (bO.functor.map ((ε m c).hom ⊵ᵣ γ)).app x ≫
          (bO.balancing (m ⊙ᵣ c) γ x).hom =
        (bO.balancing (r.toFunctor.obj ((bP.functor.obj m).obj c)) γ x).hom ≫
          (bO.functor.map (ε m c).hom).app (γ ⊙ₗ x) := by
      simpa using bO.balancing_naturality (ε m c).hom (𝟙 γ) (𝟙 x)
    have he := congrArg (fun t => (bO.functor.map t).app x) (εr' m c γ)
    simp only [Functor.map_comp, NatTrans.comp_app] at he
    change h.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) c γ)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj c) γ x).hom) ≫
        (η ((bP.functor.obj m).obj c) (γ ⊙ₗ x)).hom ≫
          (bO.functor.map (ε m c).hom).app (γ ⊙ₗ x) ≫ (bO.balancing m c (γ ⊙ₗ x)).hom =
      ((η ((bP.functor.obj m).obj (c ⊗ γ)) x).hom ≫
          (bO.functor.map (ε m (c ⊗ γ)).hom).app x ≫ (bO.balancing m (c ⊗ γ) x).hom) ≫
        (bO.functor.obj m).map (αₗ c γ x).hom
    simp only [Category.assoc]
    rw [← bO.pentagon m c γ x, h.toFunctor.map_comp, Category.assoc, reassoc_of% ηB',
      reassoc_of% η₁, ← reassoc_of% hbn, reassoc_of% he]
    rfl
  · intro α m c x
    have hn := δₗ_naturality_right (bO.functor.flip.obj x) α (ε m c).hom
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hn
    have he := congrArg (fun t => (bO.functor.map t).app x) (εl' α m c)
    simp only [Functor.map_comp, NatTrans.comp_app] at he
    have hb := hO.2.2.2.1 α m c x
    have hp : h.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj c) α m)).app x) ≫
          (η (α ⊙ₗ (bP.functor.obj m).obj c) x).hom =
        (η ((bP.functor.obj (α ⊙ₗ m)).obj c) x).hom ≫
          (bO.functor.map (r.toFunctor.map (δₗ (bP.functor.flip.obj c) α m))).app x :=
      η₁ _ x
    have hl := ηl α ((bP.functor.obj m).obj c) x
    simp only [BimoduleFunctor.id_obj] at hl
    change h.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj c) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj c)) ≫
        δₗ h.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj c)).obj x) ≫
          α ⊴ₗ ((η ((bP.functor.obj m).obj c) x).hom ≫ (bO.functor.map (ε m c).hom).app x ≫
            (bO.balancing m c x).hom) =
      ((η ((bP.functor.obj (α ⊙ₗ m)).obj c) x).hom ≫
          (bO.functor.map (ε (α ⊙ₗ m) c).hom).app x ≫ (bO.balancing (α ⊙ₗ m) c x).hom) ≫
        δₗ (bO.functor.flip.obj (c ⊙ₗ x)) α m
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [hb, h.toFunctor.map_comp, Category.assoc, reassoc_of% hl, reassoc_of% hp]
    erw [← reassoc_of% hn, reassoc_of% he]
  · intro m c x d
    have hb := hO.2.2.2.2 m c x d
    have h2 := hO.2.1 (ε m c).hom x d
    change h.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj c)) x d) ≫
        δᵣ h.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj c)).obj x) d ≫
          (((η ((bP.functor.obj m).obj c) x).hom ≫ (bO.functor.map (ε m c).hom).app x ≫
            (bO.balancing m c x).hom) ⊵ᵣ d) =
      ((η ((bP.functor.obj m).obj c) (x ⊙ᵣ d)).hom ≫
          (bO.functor.map (ε m c).hom).app (x ⊙ᵣ d) ≫ (bO.balancing m c (x ⊙ᵣ d)).hom) ≫
        (bO.functor.obj m).map (BimoduleCategory.middleAssocIso c x d).inv ≫
          δᵣ (bO.functor.obj m) (c ⊙ₗ x) d
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [hb, reassoc_of% ηr', reassoc_of% h2]

end RightUnit

section Identity

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P P' : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
  [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b'.functor.obj m) C]

/-- A functor induced by two identities compares the balanced functors and their lineators. -/
theorem IsInducedFunctorIso.isBalancedComparison_id {h : BimoduleFunctor k A C P P'}
    {ε : ∀ (m : M) (n : N),
      h.toFunctor.obj ((b.functor.obj m).obj n) ≅ (b'.functor.obj m).obj n}
    (hε : IsInducedFunctorIso b b' (BimoduleFunctor.id k A B M) (BimoduleFunctor.id k B C N)
      h ε) :
    PrTensorLemmas.IsBalancedComparison b b' h.toFunctor ε ∧
      (∀ (α : A) (m : M) (n : N),
        h.toFunctor.map (δₗ (b.functor.flip.obj n) α m) ≫
            δₗ h.toFunctor α ((b.functor.obj m).obj n) ≫ (α ⊴ₗ (ε m n).hom) =
          (ε (α ⊙ₗ m) n).hom ≫ δₗ (b'.functor.flip.obj n) α m) ∧
      ∀ (m : M) (n : N) (c : C),
        h.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
            δᵣ h.toFunctor ((b.functor.obj m).obj n) c ≫ ((ε m n).hom ⊵ᵣ c) =
          (ε m (n ⊙ᵣ c)).hom ≫ δᵣ (b'.functor.obj m) n c := by
  obtain ⟨εnat, εB, εl, εr⟩ := hε
  refine ⟨⟨fun f n => by simpa using εnat f (𝟙 n), fun m _ _ g => by simpa using εnat (𝟙 m) g,
      fun m β n => by simpa using εB m β n⟩,
    fun α m n => ?_, fun m n c => ?_⟩
  · have h := εl α m n
    simp only [BimoduleFunctor.δₗ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  · have h := εr m n c
    simp only [BimoduleFunctor.δᵣ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      Category.id_comp] at h
    exact h

end Identity

namespace FinBimodCat

variable {k : Type u} [Field k] {A B C : FinTensorCat.{u, u, u + 1} k} {M : FinBimodCat k A B}
  {N Q : FinBimodCat k B C} {P : FinBimodCat k A B} {X Y O : FinBimodCat k A C}

/-- The triangle: for the unit laws `r : M ⊠ B → M` and `l : B ⊠ N → N`, the associator followed
by the functor induced by the identity and `l` is isomorphic to the functor induced by `r` and
the identity. -/
theorem Composite.IsAssociator.triangle {cP : Composite M (regular B) P}
    {cX : Composite P N X} {cQ : Composite (regular B) N Q} {cY : Composite M Q Y}
    {cO : Composite M N O} {a : X ⟶ Y} (ha : Composite.IsAssociator cP cX cQ cY a)
    {r : P ⟶ M} (hr : cP.IsInduced (Composite.rightUnit M) (𝟙 M) (𝟙 (regular B)) r)
    {l : Q ⟶ N} (hl : cQ.IsInduced (Composite.leftUnit N) (𝟙 (regular B)) (𝟙 N) l)
    {h₁ : X ⟶ O} (hh₁ : cX.IsInduced cO r (𝟙 N) h₁)
    {h₂ : Y ⟶ O} (hh₂ : cY.IsInduced cO (𝟙 M) l h₂) : Nonempty (a ≫ h₂ ≅ h₁) := by
  obtain ⟨e, he⟩ := TensorCat.IsAssociator.exists_isAssociatorIso ha
  obtain ⟨ε, hε⟩ := hr
  obtain ⟨η, hη⟩ := hh₁
  obtain ⟨θ, hθ⟩ := hl
  obtain ⟨σ, hσ⟩ := hh₂
  obtain ⟨hc, hcl, hcr⟩ := IsInducedFunctorIso.isBalancedComparison_id hθ
  have k₁ := IsInducedFunctorIso.isAssociatorIso_rightUnit (bP := cP.functor)
    (bX := cX.functor) (bO := cO.functor) M.rightAction_bilinear N.leftAction_bilinear
    cO.isBimoduleBalanced hε hη
  have k₂ := IsAssociatorIso.comp he cO.isBimoduleBalanced hc hcl hcr hσ
  exact TensorCat.IsAssociator.nonempty_iso cP.isRelativeDeligneProduct
    cX.isRelativeDeligneProduct O.isFiniteAbelian.abelian
    (fun γ => P.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
    (fun d => X.rightAction_bilinear.1 d) (fun α => O.leftAction_bilinear.1 α)
    (fun d => O.rightAction_bilinear.1 d)
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced,
      (Composite.leftUnit N).isBimoduleBalanced, cO.isBimoduleBalanced, _, k₂⟩
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced,
      (Composite.leftUnit N).isBimoduleBalanced, cO.isBimoduleBalanced, _, k₁⟩

end FinBimodCat

end TensorCat
