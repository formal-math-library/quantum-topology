import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.TrifunctorExtension

/-!
# Balancings on dense subcategories

For a bifunctor cocontinuous in each variable on module categories with cocontinuous actions, a
balancing is given by a natural family on small dense subcategories, and the pentagon and triangle
identities need only be checked there.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v u u₁ u₂ u₃

/-- Natural families out of a cocontinuous functor which agree on a dense subcategory are equal. -/
theorem natural_eq_of_dense {ℬ : Type v} [SmallCategory ℬ] {D : Type u₁} [Category.{v} D]
    (j : ℬ ⥤ D) [j.IsDense] {L : Type u} [Category.{v} L] {F G : D ⥤ L}
    [PreservesColimitsOfSize.{v, v} F] (f g : ∀ x, F.obj x ⟶ G.obj x)
    (hf : ∀ {x y} (u : x ⟶ y), F.map u ≫ f y = f x ≫ G.map u)
    (hg : ∀ {x y} (u : x ⟶ y), F.map u ≫ g y = g x ≫ G.map u)
    (h : ∀ b, f (j.obj b) = g (j.obj b)) (x : D) : f x = g x :=
  congr_app ((whiskerLeft_bijective_of_isDense j F G).1
    (a₁ := { app := f, naturality := fun _ _ u ↦ hf u })
    (a₂ := { app := g, naturality := fun _ _ u ↦ hg u }) (NatTrans.ext (funext h))) x

theorem isoSquare_inv {L : Type u} [Category.{v} L] {a b c d : L} (e₁ : a ≅ c) (e₂ : b ≅ d)
    (f : a ⟶ b) (g : c ⟶ d) (h : f ≫ e₂.hom = e₁.hom ≫ g) : g ≫ e₂.inv = e₁.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h]

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [MonoidalLeftAction A N]
  {L : Type u} [Category.{v} L] (F : M ⥤ N ⥤ L)

variable (A) in
/-- The trifunctor `(m, a, n) ↦ F (m ⊙ᵣ a) n`. -/
abbrev balanceSource : M ⥤ A ⥤ N ⥤ L :=
  (MonoidalRightAction.curriedAction A M).flip ⋙ (Functor.whiskeringRight A M (N ⥤ L)).obj F

variable (A) in
/-- The trifunctor `(m, a, n) ↦ F m (a ⊙ₗ n)`. -/
abbrev balanceTarget : M ⥤ A ⥤ N ⥤ L :=
  F ⋙ Functor.whiskeringRight N N L ⋙
    (Functor.whiskeringLeft A (N ⥤ N) (N ⥤ L)).obj (MonoidalLeftAction.curriedAction A N)

variable [hMa : ∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M a)]
  [hMm : ∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft A m)]
  [hNa : ∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft N a)]
  [hNn : ∀ n : N, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight A n)]
  [hF : ∀ m, PreservesColimitsOfSize.{v, v} (F.obj m)]
  [hF' : ∀ n, PreservesColimitsOfSize.{v, v} (F.flip.obj n)]
  {ℳ 𝒜 𝒩 : Type v} [SmallCategory ℳ] [SmallCategory 𝒜] [SmallCategory 𝒩]
  (i : ℳ ⥤ M) [i.IsDense] (j : 𝒜 ⥤ A) [j.IsDense] (l : 𝒩 ⥤ N) [l.IsDense]

include hMa hMm hNa hNn hF hF' in
/-- A natural family of isomorphisms on dense subcategories extends uniquely to a natural
isomorphism between the two sides of a balancing. -/
theorem exists_balanceIso
    (β : ∀ a b c, (F.obj (i.obj a ⊙ᵣ j.obj b)).obj (l.obj c) ≅
      (F.obj (i.obj a)).obj (j.obj b ⊙ₗ l.obj c))
    (h₁ : ∀ {a a'} (f : a ⟶ a') b c, (F.map (i.map f ⊵ᵣ j.obj b)).app (l.obj c) ≫ (β a' b c).hom =
      (β a b c).hom ≫ (F.map (i.map f)).app (j.obj b ⊙ₗ l.obj c))
    (h₂ : ∀ a {b b'} (g : b ⟶ b') c, (F.map (i.obj a ⊴ᵣ j.map g)).app (l.obj c) ≫ (β a b' c).hom =
      (β a b c).hom ≫ (F.obj (i.obj a)).map (j.map g ⊵ₗ l.obj c))
    (h₃ : ∀ a b {c c'} (h : c ⟶ c'), (F.obj (i.obj a ⊙ᵣ j.obj b)).map (l.map h) ≫ (β a b c').hom =
      (β a b c).hom ≫ (F.obj (i.obj a)).map (j.obj b ⊴ₗ l.map h))
    :
    ∃ η : balanceSource A F ≅ balanceTarget A F, ∀ a b c,
      ((η.hom.app (i.obj a)).app (j.obj b)).app (l.obj c) = (β a b c).hom := by
  have hS₁ : ∀ (a : A) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceSource A F).flip.obj a).flip.obj n) := fun a n ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalRightAction.actionRight M a ⋙ F.flip.obj n))
  have hS₂ : ∀ (m : M) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceSource A F).obj m).flip.obj n) := fun m n ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalRightAction.actionLeft A m ⋙ F.flip.obj n))
  have hS₃ : ∀ (m : M) (a : A), PreservesColimitsOfSize.{v, v}
      (((balanceSource A F).obj m).obj a) := fun m a ↦ hF (m ⊙ᵣ a)
  have hT₁ : ∀ (a : A) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceTarget A F).flip.obj a).flip.obj n) := fun a n ↦ hF' (a ⊙ₗ n)
  have hT₂ : ∀ (m : M) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceTarget A F).obj m).flip.obj n) := fun m n ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalLeftAction.actionRight A n ⋙ F.obj m))
  have hT₃ : ∀ (m : M) (a : A), PreservesColimitsOfSize.{v, v}
      (((balanceTarget A F).obj m).obj a) := fun m a ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalLeftAction.actionLeft N a ⋙ F.obj m))
  obtain ⟨η, hη, -⟩ := existsUnique_trinatTrans i j l (balanceSource A F) (balanceTarget A F)
    hS₁ hS₂ hS₃ (fun a b c ↦ (β a b c).hom) h₁ h₂ h₃
  obtain ⟨θ, hθ, -⟩ := existsUnique_trinatTrans i j l (balanceTarget A F) (balanceSource A F)
    hT₁ hT₂ hT₃ (fun a b c ↦ (β a b c).inv)
    (fun f b c ↦ isoSquare_inv (β _ b c) (β _ b c) _ _ (h₁ f b c))
    (fun a _ _ g c ↦ isoSquare_inv (β a _ c) (β a _ c) _ _ (h₂ a g c))
    (fun a b _ _ h ↦ isoSquare_inv (β a b _) (β a b _) _ _ (h₃ a b h))
  refine ⟨⟨η, θ, ?_, ?_⟩, hη⟩
  · exact (existsUnique_trinatTrans i j l _ _ hS₁ hS₂ hS₃ (fun _ _ _ ↦ 𝟙 _)
      (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)).unique
      (fun a b c ↦ by
        change ((η.app _).app _).app _ ≫ ((θ.app _).app _).app _ = _
        rw [hη, hθ]; exact (β a b c).hom_inv_id) fun _ _ _ ↦ rfl
  · exact (existsUnique_trinatTrans i j l _ _ hT₁ hT₂ hT₃ (fun _ _ _ ↦ 𝟙 _)
      (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)).unique
      (fun a b c ↦ by
        change ((θ.app _).app _).app _ ≫ ((η.app _).app _).app _ = _
        rw [hη, hθ]; exact (β a b c).inv_hom_id) fun _ _ _ ↦ rfl

omit hNa hNn in
include hMa hMm hF hF' in
/-- A transformation of bifunctors commutes with two natural families between the sides of a
balancing as soon as it does so on dense subcategories. -/
theorem balance_comm_of_dense {G : M ⥤ N ⥤ L}
    (η : balanceSource A F ⟶ balanceTarget A F) (θ : balanceSource A G ⟶ balanceTarget A G)
    (φ : F ⟶ G)
    (h : ∀ x y z, ((η.app (i.obj x)).app (j.obj y)).app (l.obj z) ≫
        (φ.app (i.obj x)).app (j.obj y ⊙ₗ l.obj z) =
      (φ.app (i.obj x ⊙ᵣ j.obj y)).app (l.obj z) ≫
        ((θ.app (i.obj x)).app (j.obj y)).app (l.obj z))
    (m : M) (a : A) (n : N) :
    ((η.app m).app a).app n ≫ (φ.app m).app (a ⊙ₗ n) =
      (φ.app (m ⊙ᵣ a)).app n ≫ ((θ.app m).app a).app n := by
  let t : balanceTarget A F ⟶ balanceTarget A G := Functor.whiskerRight φ
    (Functor.whiskeringRight N N L ⋙
      (Functor.whiskeringLeft A (N ⥤ N) (N ⥤ L)).obj (MonoidalLeftAction.curriedAction A N))
  let s : balanceSource A F ⟶ balanceSource A G :=
    Functor.whiskerLeft (MonoidalRightAction.curriedAction A M).flip
      ((Functor.whiskeringRight A M (N ⥤ L)).map φ)
  have hS₁ : ∀ (a : A) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceSource A F).flip.obj a).flip.obj n) := fun a n ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalRightAction.actionRight M a ⋙ F.flip.obj n))
  have hS₂ : ∀ (m : M) (n : N), PreservesColimitsOfSize.{v, v}
      (((balanceSource A F).obj m).flip.obj n) := fun m n ↦
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      (MonoidalRightAction.actionLeft A m ⋙ F.flip.obj n))
  have he : η ≫ t = s ≫ θ :=
    (existsUnique_trinatTrans i j l (balanceSource A F) (balanceTarget A G) hS₁ hS₂
      (fun m a ↦ hF (m ⊙ᵣ a)) (fun x y z ↦ (((η ≫ t).app (i.obj x)).app (j.obj y)).app (l.obj z))
      (fun f b c ↦ congr_app (congr_app ((η ≫ t).naturality (i.map f)) (j.obj b)) (l.obj c))
      (fun a _ _ g c ↦ congr_app (((η ≫ t).app (i.obj a)).naturality (j.map g)) (l.obj c))
      (fun a b _ _ h ↦ (((η ≫ t).app (i.obj a)).app (j.obj b)).naturality (l.map h))).unique
      (fun _ _ _ ↦ rfl) fun x y z ↦ (h x y z).symm
  exact congr_app (congr_app (congr_app he m) a) n

omit hMa hMm hNa hNn hF hF'

section

variable {F}
  (η : ∀ (m : M) (a : A) (n : N), (F.obj (m ⊙ᵣ a)).obj n ⟶ (F.obj m).obj (a ⊙ₗ n))
  (n₁ : ∀ {m m' : M} (f : m ⟶ m') (a : A) (n : N),
    (F.map (f ⊵ᵣ a)).app n ≫ η m' a n = η m a n ≫ (F.map f).app (a ⊙ₗ n))
  (n₂ : ∀ (m : M) {a a' : A} (g : a ⟶ a') (n : N),
    (F.map (m ⊴ᵣ g)).app n ≫ η m a' n = η m a n ≫ (F.obj m).map (g ⊵ₗ n))
  (n₃ : ∀ (m : M) (a : A) {n n' : N} (h : n ⟶ n'),
    (F.obj (m ⊙ᵣ a)).map h ≫ η m a n' = η m a n ≫ (F.obj m).map (a ⊴ₗ h))

include hMa hMm hF hF' n₁ n₂ n₃ in
/-- The pentagon identity holds as soon as it holds on dense subcategories. -/
theorem balance_pentagon_of_dense
    [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorLeft a)]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorRight a)]
    (h : ∀ (x : ℳ) (y y' : 𝒜) (z : 𝒩),
      η (i.obj x) (j.obj y ⊗ j.obj y') (l.obj z) ≫
          (F.obj (i.obj x)).map (αₗ (j.obj y) (j.obj y') (l.obj z)).hom =
        (F.map (αᵣ (i.obj x) (j.obj y) (j.obj y')).hom).app (l.obj z) ≫
          η (i.obj x ⊙ᵣ j.obj y) (j.obj y') (l.obj z) ≫
            η (i.obj x) (j.obj y) (j.obj y' ⊙ₗ l.obj z))
    (m : M) (a b : A) (n : N) :
    η m (a ⊗ b) n ≫ (F.obj m).map (αₗ a b n).hom =
      (F.map (αᵣ m a b).hom).app n ≫ η (m ⊙ᵣ a) b n ≫
        η m a (b ⊙ₗ n) := by
  have sq' (n : N) {a b c d : M} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {t : c ⟶ d}
      (e : p ≫ q = r ≫ t) {X : L} (Y : (F.obj d).obj n ⟶ X) :
      (F.map p).app n ≫ (F.map q).app n ≫ Y = (F.map r).app n ≫ (F.map t).app n ≫ Y := by
    rw [← Category.assoc, ← NatTrans.comp_app, ← F.map_comp, e, F.map_comp, NatTrans.comp_app,
      Category.assoc]
  -- the variable of `N`
  have e₄ (x : ℳ) (y y' : 𝒜) : ∀ n : N,
      η (i.obj x) (j.obj y ⊗ j.obj y') n ≫
          (F.obj (i.obj x)).map (αₗ (j.obj y) (j.obj y') n).hom =
        (F.map (αᵣ (i.obj x) (j.obj y) (j.obj y')).hom).app n ≫
          η (i.obj x ⊙ᵣ j.obj y) (j.obj y') n ≫
            η (i.obj x) (j.obj y) (j.obj y' ⊙ₗ n) := by
    refine natural_eq_of_dense l (F := F.obj (i.obj x ⊙ᵣ (j.obj y ⊗ j.obj y')))
      (G := MonoidalLeftAction.actionLeft N (j.obj y') ⋙
        MonoidalLeftAction.actionLeft N (j.obj y) ⋙ F.obj (i.obj x)) _ _
      (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (h x y y')
    · change (F.obj (i.obj x ⊙ᵣ (j.obj y ⊗ j.obj y'))).map u ≫ _ ≫ _ =
        (_ ≫ _) ≫ (F.obj (i.obj x)).map (j.obj y ⊴ₗ (j.obj y' ⊴ₗ u))
      rw [reassoc_of% n₃, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun t ↦ _ ≫ (F.obj (i.obj x)).map t) (by simp)
    · change (F.obj (i.obj x ⊙ᵣ (j.obj y ⊗ j.obj y'))).map u ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (F.obj (i.obj x)).map (j.obj y ⊴ₗ (j.obj y' ⊴ₗ u))
      rw [(F.map _).naturality_assoc, reassoc_of% n₃, n₃]
      simp only [Category.assoc]
  -- the second acting object
  have e₃ (x : ℳ) (y : 𝒜) (n : N) : ∀ b : A,
      η (i.obj x) (j.obj y ⊗ b) n ≫
          (F.obj (i.obj x)).map (αₗ (j.obj y) b n).hom =
        (F.map (αᵣ (i.obj x) (j.obj y) b).hom).app n ≫
          η (i.obj x ⊙ᵣ j.obj y) b n ≫
            η (i.obj x) (j.obj y) (b ⊙ₗ n) := by
    refine natural_eq_of_dense j
      (F := tensorLeft (j.obj y) ⋙ MonoidalRightAction.actionLeft A (i.obj x) ⋙ F.flip.obj n)
      (G := MonoidalLeftAction.actionRight A n ⋙
        MonoidalLeftAction.actionLeft N (j.obj y) ⋙ F.obj (i.obj x)) _ _
      (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (fun y' ↦ e₄ x y y' n)
    · change (F.map (i.obj x ⊴ᵣ (j.obj y ◁ u))).app n ≫ _ ≫ _ =
        (_ ≫ _) ≫ (F.obj (i.obj x)).map (j.obj y ⊴ₗ (u ⊵ₗ n))
      rw [reassoc_of% n₂, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun t ↦ _ ≫ (F.obj (i.obj x)).map t) (by simp)
    · change (F.map (i.obj x ⊴ᵣ (j.obj y ◁ u))).app n ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (F.obj (i.obj x)).map (j.obj y ⊴ₗ (u ⊵ₗ n))
      rw [sq' n (r := (αᵣ _ _ c).hom) (t := (i.obj x ⊙ᵣ j.obj y) ⊴ᵣ u) (by simp),
        reassoc_of% n₂, n₃]
      simp only [Category.assoc]
  -- the first acting object
  have e₂ (x : ℳ) (b : A) (n : N) : ∀ a : A,
      η (i.obj x) (a ⊗ b) n ≫ (F.obj (i.obj x)).map (αₗ a b n).hom =
        (F.map (αᵣ (i.obj x) a b).hom).app n ≫
          η (i.obj x ⊙ᵣ a) b n ≫ η (i.obj x) a (b ⊙ₗ n) := by
    refine natural_eq_of_dense j
      (F := tensorRight b ⋙ MonoidalRightAction.actionLeft A (i.obj x) ⋙ F.flip.obj n)
      (G := MonoidalLeftAction.actionRight A (b ⊙ₗ n) ⋙ F.obj (i.obj x)) _ _
      (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (fun y ↦ e₃ x y n b)
    · change (F.map (i.obj x ⊴ᵣ (u ▷ b))).app n ≫ _ ≫ _ =
        (_ ≫ _) ≫ (F.obj (i.obj x)).map (u ⊵ₗ (b ⊙ₗ n))
      rw [reassoc_of% n₂, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun t ↦ _ ≫ (F.obj (i.obj x)).map t) (by simp)
    · change (F.map (i.obj x ⊴ᵣ (u ▷ b))).app n ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (F.obj (i.obj x)).map (u ⊵ₗ (b ⊙ₗ n))
      rw [sq' n (r := (αᵣ _ c b).hom) (t := (i.obj x ⊴ᵣ u) ⊵ᵣ b) (by simp),
        reassoc_of% n₁, n₂]
      simp only [Category.assoc]
  refine natural_eq_of_dense i
    (F := MonoidalRightAction.actionRight M (a ⊗ b) ⋙ F.flip.obj n)
    (G := F.flip.obj (a ⊙ₗ b ⊙ₗ n))
    (fun m ↦ η m (a ⊗ b) n ≫ (F.obj m).map (αₗ a b n).hom)
    (fun m ↦ (F.map (αᵣ m a b).hom).app n ≫ η (m ⊙ᵣ a) b n ≫ η m a (b ⊙ₗ n))
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (fun x ↦ e₂ x b n a) m
  · change (F.map (u ⊵ᵣ (a ⊗ b))).app n ≫ _ ≫ _ = (_ ≫ _) ≫ (F.map u).app (a ⊙ₗ b ⊙ₗ n)
    rw [reassoc_of% n₁, Category.assoc, NatTrans.naturality]
  · change (F.map (u ⊵ᵣ (a ⊗ b))).app n ≫ _ ≫ _ ≫ _ =
      (_ ≫ _ ≫ _) ≫ (F.map u).app (a ⊙ₗ b ⊙ₗ n)
    rw [sq' n (r := (αᵣ c a b).hom) (t := (u ⊵ᵣ a) ⊵ᵣ b) (by simp), reassoc_of% n₁, n₁]
    simp only [Category.assoc]

include hMa hF' n₁ n₃ in
/-- The triangle identity holds as soon as it holds on dense subcategories. -/
theorem balance_triangle_of_dense
    (h : ∀ (x : ℳ) (z : 𝒩), η (i.obj x) (𝟙_ A) (l.obj z) ≫
      (F.obj (i.obj x)).map (λₗ (l.obj z)).hom = (F.map (ρᵣ (i.obj x)).hom).app (l.obj z))
    [∀ m, PreservesColimitsOfSize.{v, v} (F.obj m)]
    (m : M) (n : N) :
    η m (𝟙_ A) n ≫ (F.obj m).map (λₗ n).hom = (F.map (ρᵣ m).hom).app n := by
  have e (x : ℳ) : ∀ n : N, η (i.obj x) (𝟙_ A) n ≫
      (F.obj (i.obj x)).map (λₗ n).hom = (F.map (ρᵣ (i.obj x)).hom).app n := by
    refine natural_eq_of_dense l (F := F.obj (i.obj x ⊙ᵣ 𝟙_ A)) (G := F.obj (i.obj x)) _ _
      (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (h x)
    · rw [reassoc_of% n₃, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun t ↦ _ ≫ (F.obj (i.obj x)).map t) (by simp)
    · exact (F.map _).naturality u
  refine natural_eq_of_dense i (F := MonoidalRightAction.actionRight M (𝟙_ A) ⋙ F.flip.obj n)
    (G := F.flip.obj n) (fun m ↦ η m (𝟙_ A) n ≫ (F.obj m).map (λₗ n).hom)
    (fun m ↦ (F.map (ρᵣ m).hom).app n) (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) (fun x ↦ e x n) m
  · change (F.map (u ⊵ᵣ 𝟙_ A)).app n ≫ _ ≫ _ = (_ ≫ _) ≫ (F.map u).app n
    rw [reassoc_of% n₁, Category.assoc, NatTrans.naturality]
  · change (F.map (u ⊵ᵣ 𝟙_ A)).app n ≫ (F.map (ρᵣ c').hom).app n =
      (F.map (ρᵣ c).hom).app n ≫ (F.map u).app n
    simp [← NatTrans.comp_app, ← Functor.map_comp]

end

end Canon
