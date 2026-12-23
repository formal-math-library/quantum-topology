import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CocontinuousExtension

/-!
# Trifunctors on dense subcategories

Transformations out of a functor of three variables which is cocontinuous in each of them are
given by natural families on triples from small dense subcategories.
-/

open CategoryTheory Limits

namespace Canon

universe w u₁ u₂ u₃ u

variable {ℳ : Type w} [SmallCategory ℳ] {M : Type u₁} [Category.{w} M] (i : ℳ ⥤ M) [i.IsDense]
  {𝒜 : Type w} [SmallCategory 𝒜] {A : Type u₂} [Category.{w} A] (j : 𝒜 ⥤ A) [j.IsDense]
  {𝒩 : Type w} [SmallCategory 𝒩] {N : Type u₃} [Category.{w} N] (l : 𝒩 ⥤ N) [l.IsDense]
  {L : Type u} [Category.{w} L] (X Y : M ⥤ A ⥤ N ⥤ L)
  (hM : ∀ a n, PreservesColimitsOfSize.{w, w} ((X.flip.obj a).flip.obj n))
  (hA : ∀ m n, PreservesColimitsOfSize.{w, w} ((X.obj m).flip.obj n))
  (hN : ∀ m a, PreservesColimitsOfSize.{w, w} ((X.obj m).obj a))

include hM hA hN in
/-- A family of maps on triples from dense subcategories which is natural in each variable extends
uniquely to a transformation of trifunctors. -/
theorem existsUnique_trinatTrans
    (τ : ∀ a b c, ((X.obj (i.obj a)).obj (j.obj b)).obj (l.obj c) ⟶
      ((Y.obj (i.obj a)).obj (j.obj b)).obj (l.obj c))
    (hτ₁ : ∀ {a a'} (f : a ⟶ a') b c,
      ((X.map (i.map f)).app (j.obj b)).app (l.obj c) ≫ τ a' b c =
        τ a b c ≫ ((Y.map (i.map f)).app (j.obj b)).app (l.obj c))
    (hτ₂ : ∀ a {b b'} (g : b ⟶ b') c,
      ((X.obj (i.obj a)).map (j.map g)).app (l.obj c) ≫ τ a b' c =
        τ a b c ≫ ((Y.obj (i.obj a)).map (j.map g)).app (l.obj c))
    (hτ₃ : ∀ a b {c c'} (h : c ⟶ c'),
      ((X.obj (i.obj a)).obj (j.obj b)).map (l.map h) ≫ τ a b c' =
        τ a b c ≫ ((Y.obj (i.obj a)).obj (j.obj b)).map (l.map h)) :
    ∃! η : X ⟶ Y, ∀ a b c, ((η.app (i.obj a)).app (j.obj b)).app (l.obj c) = τ a b c := by
  let W := (Functor.whiskeringRight A (N ⥤ L) (𝒩 ⥤ L)).obj ((Functor.whiskeringLeft 𝒩 N L).obj l)
  have hM' : ∀ a, PreservesColimitsOfSize.{w, w} ((X ⋙ W).flip.obj a) := fun a ↦
    ⟨fun {J} _ ↦ preservesColimitsOfShape_of_evaluation _ J fun c ↦ by
      have := hM a (l.obj c)
      exact inferInstanceAs (PreservesColimitsOfShape J ((X.flip.obj a).flip.obj (l.obj c)))⟩
  have hA' : ∀ m, PreservesColimitsOfSize.{w, w} ((X ⋙ W).obj m) := fun m ↦
    ⟨fun {J} _ ↦ preservesColimitsOfShape_of_evaluation _ J fun c ↦ by
      have := hA m (l.obj c)
      exact inferInstanceAs (PreservesColimitsOfShape J ((X.obj m).flip.obj (l.obj c)))⟩
  have hl (m : M) (a : A) (F : N ⥤ L) : Function.Bijective
      (fun η : (X.obj m).obj a ⟶ F ↦ Functor.whiskerLeft l η) := by
    have := hN m a
    exact whiskerLeft_bijective_of_isDense l _ _
  have hW := whiskerLeft₂_bijective_of_isDense (j := j) i (X ⋙ W) (Y ⋙ W)
  refine existsUnique_of_exists_of_unique ?_ fun η θ hη hθ ↦ ?_
  · obtain ⟨σ, hσ⟩ := hW.2
      { app := fun a ↦
          { app := fun b ↦ { app := fun c ↦ τ a b c, naturality := fun _ _ h ↦ hτ₃ a b h }
            naturality := fun _ _ g ↦ NatTrans.ext (funext (hτ₂ a g)) }
        naturality := fun _ _ f ↦
          NatTrans.ext (funext fun b ↦ NatTrans.ext (funext (hτ₁ f b))) }
    choose t ht using fun m a ↦ (hl m a _).2 ((σ.app m).app a)
    replace ht : ∀ m a, Functor.whiskerLeft l (t m a) = (σ.app m).app a := ht
    refine ⟨{ app := fun m ↦ { app := fun a ↦ t m a,
                               naturality := fun a a' g ↦ (hl m a _).1 ?_ }
              naturality := fun m m' f ↦ NatTrans.ext (funext fun a ↦ (hl m a _).1 ?_) },
      fun a b c ↦ ?_⟩
    · change Functor.whiskerLeft l (_ ≫ _) = Functor.whiskerLeft l (_ ≫ _)
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ht, ht]
      exact (σ.app m).naturality g
    · change Functor.whiskerLeft l (_ ≫ t m' a) = Functor.whiskerLeft l (t m a ≫ _)
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ht, ht]
      exact congr_app (σ.naturality f) a
    · exact (congr_app (ht _ _) c).trans (congr_app (congr_app (congr_app hσ a) b) c)
  · have h : Functor.whiskerRight η W = Functor.whiskerRight θ W := hW.1 (NatTrans.ext
      (funext fun a ↦ NatTrans.ext (funext fun b ↦ NatTrans.ext (funext fun c ↦
        (hη a b c).trans (hθ a b c).symm))))
    exact NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦
      (hl m a _).1 (congr_app (congr_app h m) a)))

end Canon
