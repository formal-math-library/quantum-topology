/-
Every relative Deligne–Kelly tensor product of bimodule categories is a composite of bimodule
categories for the actions inherited from the outer ones.
-/
import Canon.Lemmas.PrTensor.InheritedLeftAction
import Canon.Lemmas.PrTensor.InheritedRightAction

/-!
# The bimodule structure of a relative Deligne–Kelly tensor product

Let `M` be an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `U : M × N → Q` a
relative Deligne–Kelly tensor product over `B`. The inherited actions of `A` and of `C` on `Q`
commute up to a middle associator, so that `Q` is an `A`–`C`-bimodule category and `U` a
balanced functor of bimodule categories.

* `PrTensorLemmas.exists_middleAssociator`: the middle associator of the inherited actions.
* `PrTensorLemmas.exists_bimoduleStructure`: the bimodule category `Q` with the bimodule
  structure of `U`.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {U : TensorCat.BalancedFunctor k B M N Q}

section middle

variable [MonoidalLeftAction A Q] [MonoidalRightAction C Q]

/-- Inherited left and right actions on a relative Deligne–Kelly tensor product commute up to
a middle associator, which at the objects `U (m, n)` is the composite of the lineators. -/
theorem exists_middleAssociator (hU : IsRelativeDeligneKellyProduct k U)
    (hl : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A Q))
    (hr : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C Q))
    (p : ∀ (a : A) (m : M) (n : N),
      (U.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (U.functor.obj m).obj n)
    (s : ∀ (m : M) (n : N) (c : C),
      (U.functor.obj m).obj (n ⊙ᵣ c) ≅ (U.functor.obj m).obj n ⊙ᵣ c)
    (p₁ : ∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (U.functor.map (f ⊵ₗ m)).app n ≫ (p a' m n).hom =
        (p a m n).hom ≫ f ⊵ₗ (U.functor.obj m).obj n)
    (p₂ : ∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
      (U.functor.map (a ⊴ₗ f)).app n ≫ (p a m' n).hom =
        (p a m n).hom ≫ a ⊴ₗ (U.functor.map f).app n)
    (p₃ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (U.functor.obj (a ⊙ₗ m)).map g ≫ (p a m n').hom =
        (p a m n).hom ≫ a ⊴ₗ (U.functor.obj m).map g)
    (p₄ : ∀ (a a' : A) (m : M) (n : N),
      (p (a ⊗ a') m n).hom ≫ (αₗ a a' ((U.functor.obj m).obj n)).hom =
        (U.functor.map (αₗ a a' m).hom).app n ≫ (p a (a' ⊙ₗ m) n).hom ≫
          a ⊴ₗ (p a' m n).hom)
    (p₅ : ∀ (m : M) (n : N), (p (𝟙_ A) m n).hom ≫ (λₗ[A] ((U.functor.obj m).obj n)).hom =
      (U.functor.map (λₗ[A] m).hom).app n)
    (p₆ : ∀ (a : A) (m : M) (b : B) (n : N),
      (U.balancing (a ⊙ₗ m) b n).hom ≫ (p a m (b ⊙ₗ n)).hom =
        (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom).app n ≫
          (p a (m ⊙ᵣ b) n).hom ≫ a ⊴ₗ (U.balancing m b n).hom)
    (s₁ : ∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
      (U.functor.obj m).map (n ⊴ᵣ f) ≫ (s m n c').hom =
        (s m n c).hom ≫ (U.functor.obj m).obj n ⊴ᵣ f)
    (s₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (U.functor.map f).app (n ⊙ᵣ c) ≫ (s m' n c).hom =
        (s m n c).hom ≫ (U.functor.map f).app n ⊵ᵣ c)
    (s₃ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (c : C),
      (U.functor.obj m).map (g ⊵ᵣ c) ≫ (s m n' c).hom =
        (s m n c).hom ≫ (U.functor.obj m).map g ⊵ᵣ c)
    (s₄ : ∀ (m : M) (n : N) (c c' : C),
      (s m n (c ⊗ c')).hom ≫ (αᵣ ((U.functor.obj m).obj n) c c').hom =
        (U.functor.obj m).map (αᵣ n c c').hom ≫ (s m (n ⊙ᵣ c) c').hom ≫
          (s m n c).hom ⊵ᵣ c')
    (s₅ : ∀ (m : M) (n : N), (s m n (𝟙_ C)).hom ≫ (ρᵣ[C] ((U.functor.obj m).obj n)).hom =
      (U.functor.obj m).map (ρᵣ[C] n).hom)
    (s₆ : ∀ (m : M) (b : B) (n : N) (c : C),
      (U.balancing m b (n ⊙ᵣ c)).hom ≫
        (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫
          (s m (b ⊙ₗ n) c).hom =
      (s (m ⊙ᵣ b) n c).hom ≫ (U.balancing m b n).hom ⊵ᵣ c) :
    ∃ _ : TensorCat.BimoduleCategory A C Q, ∀ (a : A) (m : M) (n : N) (c : C),
      (p a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s m n c).hom =
        (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫
          (TensorCat.BimoduleCategory.middleAssocIso a ((U.functor.obj m).obj n) c).hom := by
  have := hU.isLocallyPresentable
  let Lf : A → Q ⥤ Q := fun a => (MonoidalLeftAction.curriedAction A Q).obj a
  let Rf : C → Q ⥤ Q := fun c => (MonoidalRightAction.curriedAction C Q).obj c
  have hLR : ∀ a c, IsCocontinuousLinear k (Lf a ⋙ Rf c) := fun a c =>
    (hl.1 a).comp k (hr.1 c)
  have hRL : ∀ a c, IsCocontinuousLinear k (Rf c ⋙ Lf a) := fun a c =>
    (hr.1 c).comp k (hl.1 a)
  have hθ : ∀ (a : A) (c : C), ∃ e : Lf a ⋙ Rf c ≅ Rf c ⋙ Lf a, ∀ (m : M) (n : N),
      (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ e.hom.app ((U.functor.obj m).obj n) =
        (p a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s m n c).hom := fun a c => by
    let θ : ∀ (m : M) (n : N), (a ⊙ₗ (U.functor.obj m).obj n) ⊙ᵣ c ≅
        a ⊙ₗ ((U.functor.obj m).obj n ⊙ᵣ c) := fun m n =>
      (Rf c).mapIso (p a m n).symm ≪≫ (s (a ⊙ₗ m) n c).symm ≪≫ p a m (n ⊙ᵣ c) ≪≫
        (Lf a).mapIso (s m n c)
    have hval : ∀ (m : M) (n : N), (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ (θ m n).hom =
        (p a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s m n c).hom := fun m n => by
      change _ ≫ (p a m n).hom ⊵ᵣ c ≫ (p a m n).inv ⊵ᵣ c ≫ (s (a ⊙ₗ m) n c).inv ≫
        (p a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s m n c).hom = _
      rw [MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
    have hcancel : ∀ (m : M) (n : N) {Z : Q}
        (x y : ((a ⊙ₗ (U.functor.obj m).obj n) ⊙ᵣ c) ⟶ Z),
        (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ x =
          (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ y → x = y := fun m n _ x y e => by
      have e' := (cancel_epi _).1 e
      exact (cancel_epi ((Rf c).mapIso (p a m n)).hom).1 e'
    have n₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
        (a ⊴ₗ (U.functor.obj m).map g) ⊵ᵣ c ≫ (θ m n').hom =
          (θ m n).hom ≫ a ⊴ₗ ((U.functor.obj m).map g ⊵ᵣ c) := fun m n n' g => by
      refine hcancel m n _ _ ?_
      rw [reassoc_of% hval, ← MonoidalLeftAction.actionHomRight_comp, ← s₃,
        MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% p₃, ← hval, reassoc_of% s₃,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ← p₃,
        MonoidalRightAction.comp_actionHomLeft_assoc]
    have n₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
        (a ⊴ₗ (U.functor.map f).app n) ⊵ᵣ c ≫ (θ m' n).hom =
          (θ m n).hom ≫ a ⊴ₗ ((U.functor.map f).app n ⊵ᵣ c) := fun {m m'} f n => by
      refine hcancel m n _ _ ?_
      rw [reassoc_of% hval, ← MonoidalLeftAction.actionHomRight_comp, ← s₂,
        MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% p₂, ← hval, reassoc_of% s₂,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ← p₂,
        MonoidalRightAction.comp_actionHomLeft_assoc]
    have n₃ : ∀ (m : M) (b : B) (n : N),
        (a ⊴ₗ (U.balancing m b n).hom) ⊵ᵣ c ≫ (θ m (b ⊙ₗ n)).hom =
          (θ (m ⊙ᵣ b) n).hom ≫ a ⊴ₗ ((U.balancing m b n).hom ⊵ᵣ c) := fun m b n => by
      refine hcancel (m ⊙ᵣ b) n _ _ ?_
      have q : ∀ n : N,
          (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app n ≫
            (U.balancing (a ⊙ₗ m) b n).hom ≫ (p a m (b ⊙ₗ n)).hom =
          (p a (m ⊙ᵣ b) n).hom ≫ a ⊴ₗ (U.balancing m b n).hom := fun n => by
        rw [p₆, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rw [reassoc_of% hval, ← MonoidalLeftAction.actionHomRight_comp, ← s₆,
        MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
        ← reassoc_of% q, ← reassoc_of% p₃, ← hval,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ← q]
      simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rw [← reassoc_of% s₂, ← reassoc_of% s₆]
    obtain ⟨e, he⟩ := exists_natIso_balanced hU (hLR a c) (hRL a c) θ n₁ n₂ n₃
    exact ⟨e, fun m n => by rw [he]; exact hval m n⟩
  choose e he using hθ
  let χ : ∀ (a : A) (q : Q) (c : C), (a ⊙ₗ q) ⊙ᵣ c ≅ a ⊙ₗ (q ⊙ᵣ c) := fun a q c => (e a c).app q
  have hχ : ∀ (a : A) (m : M) (n : N) (c : C),
      (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ (χ a ((U.functor.obj m).obj n) c).hom =
        (p a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s m n c).hom := fun a m n c => he a c m n
  have hχq : ∀ (a : A) {q q' : Q} (g : q ⟶ q') (c : C),
      (a ⊴ₗ g) ⊵ᵣ c ≫ (χ a q' c).hom = (χ a q c).hom ≫ a ⊴ₗ (g ⊵ᵣ c) := fun a _ _ g c =>
    (e a c).hom.naturality g
  have hcancel : ∀ (a : A) (c : C) (m : M) (n : N) {Z : Q}
      (x y : ((a ⊙ₗ (U.functor.obj m).obj n) ⊙ᵣ c) ⟶ Z),
      (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ x =
        (s (a ⊙ₗ m) n c).hom ≫ (p a m n).hom ⊵ᵣ c ≫ y → x = y := fun a c m n _ x y h => by
    have h' := (cancel_epi _).1 h
    exact (cancel_epi ((Rf c).mapIso (p a m n)).hom).1 h'
  have hχa : ∀ {a a' : A} (f : a ⟶ a') (q : Q) (c : C),
      (f ⊵ₗ q) ⊵ᵣ c ≫ (χ a' q c).hom = (χ a q c).hom ≫ f ⊵ₗ (q ⊙ᵣ c) := fun {a a'} f q c => by
    suffices key : Functor.whiskerRight ((MonoidalLeftAction.curriedAction A Q).map f) (Rf c) ≫
        (e a' c).hom = (e a c).hom ≫
          Functor.whiskerLeft (Rf c) ((MonoidalLeftAction.curriedAction A Q).map f) from
      congrArg (fun t => t.app q) key
    refine hU.natTrans_ext (hLR a c) (hRL a' c) _ _ fun m n => hcancel a c m n _ _ ?_
    change _ ≫ _ ≫ (f ⊵ₗ (U.functor.obj m).obj n) ⊵ᵣ c ≫
        (χ a' ((U.functor.obj m).obj n) c).hom =
      _ ≫ _ ≫ (χ a ((U.functor.obj m).obj n) c).hom ≫ f ⊵ₗ ((U.functor.obj m).obj n ⊙ᵣ c)
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← p₁,
      MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% s₂, hχ, reassoc_of% p₁,
      reassoc_of% hχ, ← MonoidalLeftAction.action_exchange]
  have hχc : ∀ (a : A) (q : Q) {c c' : C} (f : c ⟶ c'),
      (a ⊙ₗ q) ⊴ᵣ f ≫ (χ a q c').hom = (χ a q c).hom ≫ a ⊴ₗ (q ⊴ᵣ f) := fun a q c c' f => by
    suffices key : Functor.whiskerLeft (Lf a) ((MonoidalRightAction.curriedAction C Q).map f) ≫
        (e a c').hom = (e a c).hom ≫
          Functor.whiskerRight ((MonoidalRightAction.curriedAction C Q).map f) (Lf a) from
      congrArg (fun t => t.app q) key
    refine hU.natTrans_ext (hLR a c) (hRL a c') _ _ fun m n => hcancel a c m n _ _ ?_
    change _ ≫ _ ≫ (a ⊙ₗ (U.functor.obj m).obj n) ⊴ᵣ f ≫
        (χ a ((U.functor.obj m).obj n) c').hom =
      _ ≫ _ ≫ (χ a ((U.functor.obj m).obj n) c).hom ≫ a ⊴ₗ ((U.functor.obj m).obj n ⊴ᵣ f)
    rw [reassoc_of% hχ, ← MonoidalLeftAction.actionHomRight_comp, ← s₁,
      MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% p₃, ← hχ, reassoc_of% s₁,
      MonoidalRightAction.action_exchange_assoc]
  let bc : TensorCat.BimoduleCategory A C Q :=
    { middleAssocIso := χ
      middleAssocIso_hom_naturality := fun {a a' q q' c c'} f g h => by
        simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
          MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc]
        rw [hχc, reassoc_of% hχq, reassoc_of% hχa]
      pentagon_left := fun a a' q c => by
        have nx : ∀ {q q' : Q} (g : q ⟶ q'), ((a ⊗ a') ⊴ₗ g) ⊵ᵣ c ≫ (αₗ a a' q').hom ⊵ᵣ c ≫
            (χ a (a' ⊙ₗ q') c).hom ≫ a ⊴ₗ (χ a' q' c).hom =
            ((αₗ a a' q).hom ⊵ᵣ c ≫ (χ a (a' ⊙ₗ q) c).hom ≫ a ⊴ₗ (χ a' q c).hom) ≫
              a ⊴ₗ (a' ⊴ₗ (g ⊵ᵣ c)) := fun {q q'} g => by
          have n₁ : ((a ⊗ a') ⊴ₗ g) ⊵ᵣ c ≫ (αₗ a a' q').hom ⊵ᵣ c =
              (αₗ a a' q).hom ⊵ᵣ c ≫ (a ⊴ₗ (a' ⊴ₗ g)) ⊵ᵣ c := by
            rw [← MonoidalRightAction.comp_actionHomLeft,
              ← MonoidalRightAction.comp_actionHomLeft]
            congr 1
            simp
          rw [reassoc_of% n₁, reassoc_of% hχq, ← MonoidalLeftAction.actionHomRight_comp, hχq]
          simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
        have ny : ∀ {q q' : Q} (g : q ⟶ q'), ((a ⊗ a') ⊴ₗ g) ⊵ᵣ c ≫
            (χ (a ⊗ a') q' c).hom ≫ (αₗ a a' (q' ⊙ᵣ c)).hom =
            ((χ (a ⊗ a') q c).hom ≫ (αₗ a a' (q ⊙ᵣ c)).hom) ≫
              a ⊴ₗ (a' ⊴ₗ (g ⊵ᵣ c)) := fun g => by
          rw [reassoc_of% hχq]
          simp
        let x : Lf (a ⊗ a') ⋙ Rf c ⟶ Rf c ⋙ Lf a' ⋙ Lf a :=
          { app := fun q => (αₗ a a' q).hom ⊵ᵣ c ≫ (χ a (a' ⊙ₗ q) c).hom ≫
              a ⊴ₗ (χ a' q c).hom
            naturality := fun _ _ g => nx g }
        let y : Lf (a ⊗ a') ⋙ Rf c ⟶ Rf c ⋙ Lf a' ⋙ Lf a :=
          { app := fun q => (χ (a ⊗ a') q c).hom ≫ (αₗ a a' (q ⊙ᵣ c)).hom
            naturality := fun _ _ g => ny g }
        suffices key : x = y from congrArg (fun t => t.app q) key
        refine hU.natTrans_ext (hLR _ c) ((hr.1 c).comp k ((hl.1 a').comp k (hl.1 a))) _ _
          fun m n => hcancel (a ⊗ a') c m n _ _ ?_
        change _ ≫ _ ≫ (αₗ a a' _).hom ⊵ᵣ c ≫ (χ a _ c).hom ≫ a ⊴ₗ (χ a' _ c).hom =
          _ ≫ _ ≫ (χ (a ⊗ a') _ c).hom ≫ (αₗ a a' _).hom
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, p₄]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        rw [reassoc_of% hχq, ← reassoc_of% s₂, reassoc_of% hχ, reassoc_of% hχ]
        simp only [← MonoidalLeftAction.actionHomRight_comp]
        rw [hχ]
        simp only [MonoidalLeftAction.actionHomRight_comp]
        rw [← reassoc_of% p₄]
        simp
      pentagon_right := fun a q c c' => by
        have nx : ∀ {q q' : Q} (g : q ⟶ q'), (a ⊴ₗ g) ⊵ᵣ (c ⊗ c') ≫
            (χ a q' (c ⊗ c')).hom ≫ a ⊴ₗ (αᵣ q' c c').hom =
            ((χ a q (c ⊗ c')).hom ≫ a ⊴ₗ (αᵣ q c c').hom) ≫
              a ⊴ₗ ((g ⊵ᵣ c) ⊵ᵣ c') := fun {q q'} g => by
          rw [reassoc_of% hχq, ← MonoidalLeftAction.actionHomRight_comp, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp]
          congr 2
          simp
        have ny : ∀ {q q' : Q} (g : q ⟶ q'), (a ⊴ₗ g) ⊵ᵣ (c ⊗ c') ≫
            (αᵣ (a ⊙ₗ q') c c').hom ≫ (χ a q' c).hom ⊵ᵣ c' ≫ (χ a (q' ⊙ᵣ c) c').hom =
            ((αᵣ (a ⊙ₗ q) c c').hom ≫ (χ a q c).hom ⊵ᵣ c' ≫ (χ a (q ⊙ᵣ c) c').hom) ≫
              a ⊴ₗ ((g ⊵ᵣ c) ⊵ᵣ c') := fun {q q'} g => by
          have n₁ : (a ⊴ₗ g) ⊵ᵣ (c ⊗ c') ≫ (αᵣ (a ⊙ₗ q') c c').hom =
              (αᵣ (a ⊙ₗ q) c c').hom ≫ ((a ⊴ₗ g) ⊵ᵣ c) ⊵ᵣ c' := by simp
          rw [reassoc_of% n₁, ← MonoidalRightAction.comp_actionHomLeft_assoc, hχq,
            MonoidalRightAction.comp_actionHomLeft_assoc, hχq]
          simp only [Category.assoc]
        let x : Lf a ⋙ Rf (c ⊗ c') ⟶ Rf c ⋙ Rf c' ⋙ Lf a :=
          { app := fun q => (χ a q (c ⊗ c')).hom ≫ a ⊴ₗ (αᵣ q c c').hom
            naturality := fun _ _ g => nx g }
        let y : Lf a ⋙ Rf (c ⊗ c') ⟶ Rf c ⋙ Rf c' ⋙ Lf a :=
          { app := fun q => (αᵣ (a ⊙ₗ q) c c').hom ≫ (χ a q c).hom ⊵ᵣ c' ≫
              (χ a (q ⊙ᵣ c) c').hom
            naturality := fun _ _ g => ny g }
        suffices key : x = y from congrArg (fun t => t.app q) key
        refine hU.natTrans_ext (hLR a _) ((hr.1 c).comp k ((hr.1 c').comp k (hl.1 a))) _ _
          fun m n => hcancel a (c ⊗ c') m n _ _ ?_
        change _ ≫ _ ≫ (χ a _ (c ⊗ c')).hom ≫ a ⊴ₗ (αᵣ _ c c').hom =
          _ ≫ _ ≫ (αᵣ _ c c').hom ≫ (χ a _ c).hom ⊵ᵣ c' ≫ (χ a _ c').hom
        rw [reassoc_of% hχ, ← MonoidalLeftAction.actionHomRight_comp, s₄]
        simp only [MonoidalLeftAction.actionHomRight_comp]
        rw [← reassoc_of% p₃, ← reassoc_of% hχ a m (n ⊙ᵣ c) c', ← hχq,
          ← MonoidalRightAction.comp_actionHomLeft_assoc, ← hχ]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        rw [← reassoc_of% s₄]
        simp
      triangle_left := fun q c => by
        suffices key : (e (𝟙_ A) c).hom ≫ Functor.whiskerLeft (Rf c)
              (MonoidalLeftAction.actionUnitNatIso A Q).hom ≫ (Functor.rightUnitor _).hom =
            Functor.whiskerRight (MonoidalLeftAction.actionUnitNatIso A Q).hom (Rf c) ≫
              (Functor.leftUnitor _).hom by
          have h := congrArg (fun t => t.app q) key
          change (χ (𝟙_ A) q c).hom ≫ (λₗ (q ⊙ᵣ c)).hom ≫ 𝟙 _ =
            (λₗ q).hom ⊵ᵣ c ≫ 𝟙 _ at h
          simpa only [Category.comp_id] using h
        refine hU.natTrans_ext (hLR _ c) (hr.1 c) _ _ fun m n => hcancel _ c m n _ _ ?_
        change _ ≫ _ ≫ (χ (𝟙_ A) _ c).hom ≫ (λₗ[A] _).hom ≫ 𝟙 _ =
          _ ≫ _ ≫ (λₗ[A] _).hom ⊵ᵣ c ≫ 𝟙 _
        simp only [Category.comp_id]
        rw [reassoc_of% hχ, ← MonoidalRightAction.comp_actionHomLeft, p₅, ← s₂, ← p₅]
        simp
      triangle_right := fun a q => by
        suffices key : (e a (𝟙_ C)).hom ≫ Functor.whiskerRight
              (MonoidalRightAction.actionUnitNatIso C Q).hom (Lf a) ≫
                (Functor.leftUnitor _).hom =
            Functor.whiskerLeft (Lf a) (MonoidalRightAction.actionUnitNatIso C Q).hom ≫
              (Functor.rightUnitor _).hom by
          have h := congrArg (fun t => t.app q) key
          change (χ a q (𝟙_ C)).hom ≫ a ⊴ₗ (ρᵣ q).hom ≫ 𝟙 _ =
            (ρᵣ (a ⊙ₗ q)).hom ≫ 𝟙 _ at h
          simpa only [Category.comp_id] using h
        refine hU.natTrans_ext (hLR a _) (hl.1 a) _ _ fun m n => hcancel a _ m n _ _ ?_
        change _ ≫ _ ≫ (χ a _ (𝟙_ C)).hom ≫ a ⊴ₗ (ρᵣ[C] _).hom ≫ 𝟙 _ =
          _ ≫ _ ≫ (ρᵣ[C] _).hom ≫ 𝟙 _
        simp only [Category.comp_id]
        rw [reassoc_of% hχ, ← MonoidalLeftAction.actionHomRight_comp, s₅, ← p₃, ← s₅]
        simp }
  exact ⟨bc, fun a m n c => (hχ a m n c).symm⟩

end middle

/-- A relative Deligne–Kelly tensor product `U : M × N → Q` of bimodule categories carries
outer actions, cocontinuous and linear in each variable, that make `Q` a bimodule category
and `U` a balanced functor of bimodule categories. -/
theorem exists_bimoduleStructure
    (hU : IsRelativeDeligneKellyProduct k U)
    (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A M))
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C N)) :
    ∃ (_ : MonoidalLeftAction A Q) (_ : MonoidalRightAction C Q)
      (_ : TensorCat.BimoduleCategory A C Q),
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A Q) ∧
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C Q) ∧
      Nonempty (U.BimoduleStructure A C) := by
  obtain ⟨l, p, hl, p₁, p₂, p₃, p₄, p₅, p₆⟩ := exists_inheritedLeftAction hU hM
  obtain ⟨r, s, hr, s₁, s₂, s₃, s₄, s₅, s₆⟩ := exists_inheritedRightAction hU hN
  obtain ⟨bc, hbc⟩ :=
    exists_middleAssociator hU hl hr p s p₁ p₂ p₃ p₄ p₅ p₆ s₁ s₂ s₃ s₄ s₅ s₆
  refine ⟨l, r, bc, hl, hr, ⟨⟨(fun n => TensorCat.leftLinearOfLineator (U.functor.flip.obj n)
      (fun a m => p a m n) (fun f m => p₁ f m n) (fun a _ _ f => p₂ a f n)
      (fun a a' m => p₄ a a' m n) (fun m => p₅ m n),
    fun m => TensorCat.rightLinearOfLineator (U.functor.obj m) (s m) (fun n _ _ f => s₁ m n f)
      (fun g c => s₃ m g c) (fun n c c' => s₄ m n c c') (fun n => s₅ m n)),
    fun a m _ _ g => p₃ a m g, fun f n c => s₂ f n c, hbc, p₆, fun m b n c => ?_⟩⟩⟩
  exact s₆ m b n c

end PrTensorLemmas
