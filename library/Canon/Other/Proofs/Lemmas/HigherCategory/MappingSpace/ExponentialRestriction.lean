import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Restriction of exponentials of diagrams

Into an injectively fibrant diagram, restriction of exponentials along a monomorphism is an
injective fibration: the pushout-product of a monomorphism with one which is a levelwise weak
equivalence is again one.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J]

private theorem mono_app_whiskerLeft (P : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (P ◁ i) :=
  ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using w =≫ fst _ _)
    ((cancel_mono i).1 (by simpa using w =≫ snd _ _))⟩

/-- The pushout-product of two monomorphisms of simplicial sets is a monomorphism. -/
theorem mono_of_isPushout_tensor {V P A B Q : SSet.{u}} {c : V ⟶ P} {i : A ⟶ B} [Mono c] [Mono i]
    {g : P ⊗ A ⟶ Q} {h : V ⊗ B ⟶ Q} (sq : IsPushout (c ▷ A) (V ◁ i) g h) {e : Q ⟶ P ⊗ B}
    (hg : g ≫ e = P ◁ i) (hh : h ≫ e = c ▷ B) : Mono e := by
  have : ∀ l, Mono (e.app l) := fun l ↦ (mono_iff_injective _).2 fun x y hxy ↦ by
    have sql := sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l)
    have key : ∀ z, (∃ p : P.obj l × A.obj l, g.app l p = z) ∨
        ∃ q : V.obj l × B.obj l, h.app l q = z := fun z ↦
      Types.eq_or_eq_of_isPushout sql z |>.imp (fun ⟨p, hp⟩ ↦ ⟨p, hp⟩)
        fun ⟨q, hq⟩ ↦ ⟨q, hq⟩
    have cinj : Function.Injective (c.app l) :=
      (mono_iff_injective _).1 (inferInstanceAs (Mono (c.app l)))
    have iinj : Function.Injective (i.app l) :=
      (mono_iff_injective _).1 (inferInstanceAs (Mono (i.app l)))
    have eg : ∀ p : P.obj l × A.obj l, e.app l (g.app l p) = (p.1, i.app l p.2) := fun p ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hg l) p
    have eh : ∀ q : V.obj l × B.obj l, e.app l (h.app l q) = (c.app l q.1, q.2) := fun q ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hh l) q
    have glue : ∀ (p : P.obj l × A.obj l) (q : V.obj l × B.obj l),
        e.app l (g.app l p) = e.app l (h.app l q) → g.app l p = h.app l q :=
        fun ⟨p, a⟩ ⟨v, b⟩ hpq ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((eg (p, a)).symm.trans (hpq.trans (eh (v, b))))
      dsimp only at h₁ h₂
      subst h₁ h₂
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) ((v, a) : V.obj l × A.obj l)
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := key x <;> obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := key y
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((eg p).symm.trans (hxy.trans (eg q)))
      exact congrArg (fun z ↦ g.app l z) (Prod.ext h₁ (iinj h₂))
    · exact glue p q hxy
    · exact (glue q p hxy.symm).symm
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((eh p).symm.trans (hxy.trans (eh q)))
      exact congrArg (fun z ↦ h.app l z) (Prod.ext (cinj h₁) h₂)
  exact NatTrans.mono_of_mono_app _

/-- Restriction of exponentials along a monomorphism, into an injectively fibrant diagram, is an
injective fibration. -/
theorem isInjectiveFibration_pre {V P : J ⥤ SSet.{u}} (c : V ⟶ P) [Mono c] {Z : J ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z) : IsInjectiveFibration ((MonoidalClosed.pre c).app Z) := by
  intro A B i hi hw
  refine ⟨fun {u v} sq ↦ ?_⟩
  let Q := pushout (c ▷ A) (V ◁ i)
  let e : Q ⟶ P ⊗ B := pushout.desc (P ◁ i) (c ▷ B) (whisker_exchange c i).symm
  let f : Q ⟶ Z := pushout.desc (uncurry u) (uncurry v) (by
    rw [← uncurry_pre_app, sq.w, uncurry_natural_left])
  have hsq : ∀ j, IsPushout ((c ▷ A).app j) ((V ◁ i).app j)
      ((pushout.inl (c ▷ A) (V ◁ i)).app j) ((pushout.inr (c ▷ A) (V ◁ i)).app j) := fun j ↦
    (IsPushout.of_hasPushout (c ▷ A) (V ◁ i)).map ((evaluation J SSet.{u}).obj j)
  have hg : ∀ j, (pushout.inl (c ▷ A) (V ◁ i)).app j ≫ e.app j = (P.obj j) ◁ i.app j := fun j ↦ by
    rw [← NatTrans.comp_app, pushout.inl_desc]
    rfl
  have hh : ∀ j, (pushout.inr (c ▷ A) (V ◁ i)).app j ≫ e.app j = c.app j ▷ B.obj j := fun j ↦ by
    rw [← NatTrans.comp_app, pushout.inr_desc]
    rfl
  have hm : ∀ j, Mono (e.app j) := fun j ↦ mono_of_isPushout_tensor (hsq j) (hg j) (hh j)
  have hwe : IsLevelwiseWeakEquivalence e := fun j ↦ by
    have : Mono ((V ◁ i).app j) := mono_app_whiskerLeft (V.obj j) (i.app j)
    have h₁ : IsWeakEquivalence ((pushout.inl (c ▷ A) (V ◁ i)).app j) :=
      IsWeakEquivalence.of_isPushout (hsq j) ((hw j).whiskerLeft (V.obj j))
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    rw [hg]
    exact (hw j).whiskerLeft _
  obtain ⟨w, hw'⟩ := hZ e (NatTrans.mono_of_mono_app _) hwe f
  refine CommSq.HasLift.mk' ⟨curry w, uncurry_injective ?_, uncurry_injective ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    have := pushout.inl _ _ ≫= hw'
    rwa [pushout.inl_desc_assoc, pushout.inl_desc] at this
  · rw [uncurry_pre_app, uncurry_curry]
    have := pushout.inr _ _ ≫= hw'
    rwa [pushout.inr_desc_assoc, pushout.inr_desc] at this

end Canon
