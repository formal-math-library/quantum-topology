import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.MonoidalExtension
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Actions descended along a monoidal functor

Let `b : E ⥤ P` be a monoidal functor along which transformations between the admissible functors
from `P` to `M` extend uniquely. A bifunctor on `P` and `M`, admissible in each variable, which
restricts along `b` to an action of `E` on `M` is an action of `P`, compatibly with the
restriction.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] endofunctorMonoidalCategory

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction E M]
  {b : E ⥤ P} [b.Monoidal] {S : (P ⥤ M) → Prop} {S' : (M ⥤ M) → Prop}

/-- A bifunctor which restricts to an action along a monoidal functor is an action, when
transformations of admissible functors are given along that functor. -/
theorem exists_action_of_restriction
    (hext : ∀ {F G : P ⥤ M}, S F → S G → ∀ θ : b ⋙ F ⟶ b ⋙ G,
      ∃ η : F ⟶ G, ∀ x, η.app (b.obj x) = θ.app x)
    (huniq : ∀ {F G : P ⥤ M}, S F → S G → ∀ {η θ : F ⟶ G},
      (∀ x, η.app (b.obj x) = θ.app (b.obj x)) → η = θ)
    (hpre : ∀ (A : P) {F : P ⥤ M}, S F → S (tensorLeft A ⋙ F) ∧ S (tensorRight A ⋙ F))
    (hpost : ∀ {F : P ⥤ M} {G : M ⥤ M}, S F → S' G → S (F ⋙ G))
    (hcomp : ∀ {F G : M ⥤ M}, S' F → S' G → S' (F ⋙ G))
    (T : P ⥤ M ⥤ M) (hT₁ : ∀ p, S' (T.obj p)) (hT₂ : ∀ m, S (T.flip.obj m))
    (e : ∀ (x : E) (m : M), (T.obj (b.obj x)).obj m ≅ x ⊙ₗ m)
    (he₁ : ∀ {x y : E} (f : x ⟶ y) (m : M),
      (T.map (b.map f)).app m ≫ (e y m).hom = (e x m).hom ≫ f ⊵ₗ m)
    (he₂ : ∀ (x : E) {m n : M} (g : m ⟶ n),
      (T.obj (b.obj x)).map g ≫ (e x n).hom = (e x m).hom ≫ x ⊴ₗ g) :
    ∃ _ : MonoidalLeftAction P M,
      (∀ p : P, S' (actionLeft M p)) ∧ (∀ m : M, S (actionRight P m)) ∧
      ∃ θ : ∀ (x : E) (m : M), x ⊙ₗ m ≅ b.obj x ⊙ₗ m,
        (∀ {x y : E} (f : x ⟶ y) (m : M),
          f ⊵ₗ m ≫ (θ y m).hom = (θ x m).hom ≫ b.map f ⊵ₗ m) ∧
        (∀ (x : E) {m n : M} (g : m ⟶ n),
          x ⊴ₗ g ≫ (θ x n).hom = (θ x m).hom ≫ b.obj x ⊴ₗ g) ∧
        (∀ (x y : E) (m : M),
          (θ (x ⊗ y) m).hom ≫ δ b x y ⊵ₗ m ≫ (αₗ (b.obj x) (b.obj y) m).hom =
            (αₗ x y m).hom ≫ (θ x (y ⊙ₗ m)).hom ≫ b.obj x ⊴ₗ (θ y m).hom) ∧
        ∀ m : M, (θ (𝟙_ E) m).hom ≫ η b ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom := by
  let T' : P ⥤ (M ⥤ M)ᴹᵒᵖ := T ⋙ mopFunctor _
  let τ : b ⋙ T' ≅ curriedActionMop E M :=
    NatIso.ofComponents
      (fun x => (NatIso.ofComponents (F := T.obj (b.obj x)) (G := (curriedAction E M).obj x)
        (fun m => e x m) (fun g => he₂ x g)).mop)
      (fun f => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => he₁ f m)))
  let ev (m : M) : (M ⥤ M)ᴹᵒᵖ ⥤ M := unmopFunctor _ ⋙ (evaluation M M).obj m
  let Adm : (P ⥤ (M ⥤ M)ᴹᵒᵖ) → Prop := fun F =>
    (∀ m, S (F ⋙ ev m)) ∧ ∀ p, S' (F.obj p).unmop
  have app_eq : ∀ {F G : P ⥤ M}, S F → S G → ∀ (f g : ∀ p, F.obj p ⟶ G.obj p),
      (∀ {p q} (u : p ⟶ q), F.map u ≫ f q = f p ≫ G.map u) →
      (∀ {p q} (u : p ⟶ q), F.map u ≫ g q = g p ≫ G.map u) →
      (∀ x, f (b.obj x) = g (b.obj x)) → ∀ p, f p = g p := fun hF hG f g hf hg h p =>
    congr_app (huniq hF hG (η := ⟨f, fun _ _ u => hf u⟩) (θ := ⟨g, fun _ _ u => hg u⟩) h) p
  have hbij : ∀ F G, Adm F → Adm G →
      Function.Bijective fun η : F ⟶ G => Functor.whiskerLeft b η := by
    intro F G hF hG
    refine ⟨fun η η' h => ?_, fun θ => ?_⟩
    · ext p : 2
      refine MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => ?_))
      exact congr_app (huniq (hF.1 m) (hG.1 m)
        (η := Functor.whiskerRight η (ev m)) (θ := Functor.whiskerRight η' (ev m))
        fun x => congrArg (fun t => t.unmop.app m) (congr_app h x)) p
    · choose η hη using fun m => hext (hF.1 m) (hG.1 m)
        (Functor.whiskerRight θ (ev m))
      have hnat : ∀ {m n : M} (g : m ⟶ n) (p : P),
          (F.obj p).unmop.map g ≫ (η n).app p = (η m).app p ≫ (G.obj p).unmop.map g :=
        fun {m n} g p => by
        refine app_eq (hF.1 m) (hG.1 n)
          (fun p => (F.obj p).unmop.map g ≫ (η n).app p)
          (fun p => (η m).app p ≫ (G.obj p).unmop.map g) (fun {p q} u => ?_) (fun {p q} u => ?_)
          (fun x => ?_) p
        · refine ((F.map u).unmop.naturality_assoc g ((η n).app q)).symm.trans ?_
          exact (congrArg (_ ≫ ·) ((η n).naturality u)).trans (Category.assoc _ _ _).symm
        · refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (G.obj q).unmop.map g) ((η m).naturality u))).trans ?_
          exact (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) ((G.map u).unmop.naturality g).symm).trans
              (Category.assoc _ _ _).symm)
        · rw [hη, hη]
          exact (θ.app x).unmop.naturality g
      let η' : F ⟶ G :=
        { app := fun p => Quiver.Hom.mop
            ({ app := fun m => (η m).app p, naturality := fun m n g => hnat g p } :
              (F.obj p).unmop ⟶ (G.obj p).unmop)
          naturality := fun p q u =>
            MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => (η m).naturality u)) }
      exact ⟨η', NatTrans.ext (funext fun x =>
        MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => hη m x)))⟩
  obtain ⟨hM, hτ⟩ := exists_monoidal_extension (b := b) (T := T') (Adm := Adm) hbij
    ⟨fun m => hT₂ m, fun p => hT₁ p⟩
    (fun F A hF =>
      ⟨⟨fun m => ((hpre A (hF.1 m)).1 :), fun p => hF.2 (A ⊗ p)⟩,
        fun m => ((hpre A (hF.1 m)).2 :), fun p => hF.2 (p ⊗ A)⟩)
    (fun F A hF =>
      ⟨⟨fun m => (hpost (hF.1 m) (hT₁ A) :),
          fun p => (hcomp (hF.2 p) (hT₁ A) :)⟩,
        fun m => hF.1 ((T.obj A).obj m), fun p => (hcomp (hT₁ A) (hF.2 p) :)⟩)
    (Φ := curriedActionMop E M) τ
  let A : MonoidalLeftAction P M := actionOfMonoidalFunctorToEndofunctorMop T'
  let θ : ∀ (x : E) (m : M), x ⊙ₗ m ≅ b.obj x ⊙ₗ m := fun x m => (e x m).symm
  have hθ : ∀ x m, (θ x m).hom = (τ.inv.app x).unmop.app m := fun _ _ => rfl
  refine ⟨A, fun p => hT₁ p, fun m => hT₂ m, θ, fun {x y} f m => ?_, fun x {m n} g => ?_,
    fun x y m => ?_, fun m => ?_⟩
  · refine (Iso.comp_inv_eq (e y m)).2 ?_
    exact ((Category.assoc _ _ _).trans
      ((congrArg ((e x m).inv ≫ ·) (he₁ f m)).trans (Iso.inv_hom_id_assoc _ _))).symm
  · refine (Iso.comp_inv_eq (e x n)).2 ?_
    exact ((Category.assoc _ _ _).trans
      ((congrArg ((e x m).inv ≫ ·) (he₂ x g)).trans (Iso.inv_hom_id_assoc _ _))).symm
  · have h : τ.inv.app (x ⊗ y) ≫ δ (b ⋙ T') x y =
        δ (curriedActionMop E M) x y ≫ (τ.inv.app x ⊗ₘ τ.inv.app y) := by
      rw [← cancel_epi (μ (curriedActionMop E M) x y), Functor.Monoidal.μ_δ_assoc,
        ← cancel_epi (τ.hom.app x ⊗ₘ τ.hom.app y),
        ← NatTrans.IsMonoidal.tensor_assoc (τ := τ.hom)]
      simp
    exact congrArg (fun t => t.unmop.app m) h
  · have h : τ.inv.app (𝟙_ E) ≫ η (b ⋙ T') = η (curriedActionMop E M) := by
      rw [← cancel_epi (ε (curriedActionMop E M)),
        ← NatTrans.IsMonoidal.unit_assoc (τ := τ.hom)]
      simp
    exact congrArg (fun t => t.unmop.app m) h

end Canon
