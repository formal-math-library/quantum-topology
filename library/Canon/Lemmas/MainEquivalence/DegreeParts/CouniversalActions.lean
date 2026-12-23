import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects

/-!
# Actions on objects with a couniversal arrow

A group acts on the arrows from the values of a functor `F` to an object `O`, over functors `P σ`.
If such an arrow `F c ⟶ O` is couniversal for the arrows from the images of `c`, then the group acts
on `c`, in one way that keeps the arrow.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.40.

## Main definitions and results

* `MainEquivalence.squareArrow`: the image of an arrow in a strict square of functors.
* `MainEquivalence.CoarrowAction`: actions on arrows from the values of a functor.
* `MainEquivalence.CoarrowAction.actedObject`, `MainEquivalence.CoarrowAction.move`: the action on
  an object with a couniversal arrow.
* `MainEquivalence.CoarrowAction.map_move_comp`: it keeps the arrow.
-/

open CategoryTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

section Squares

variable {A A' A₀ A₀' A₁ A₁' : Type*} [Category* A] [Category* A'] [Category* A₀] [Category* A₀']
  [Category* A₁] [Category* A₁'] {F : A ⥤ A'} {F₀ : A₀ ⥤ A₀'} {F₁ : A₁ ⥤ A₁'} {s : A ⥤ A₀}
  {t : A' ⥤ A₀'} {s₁ : A₀ ⥤ A₁} {t₁ : A₀' ⥤ A₁'} {s₂ : A ⥤ A₁} {t₂ : A' ⥤ A₁'} {O : A'} {O₀ : A₀'}
  {O₁ : A₁'} {c : A}

/-- The image of an arrow from a value of a functor in a strict square. -/
def squareArrow (e : F ⋙ t = s ⋙ F₀) (hO : t.obj O = O₀) (w : F.obj c ⟶ O) :
    F₀.obj (s.obj c) ⟶ O₀ :=
  eqToHom (Functor.congr_obj e c).symm ≫ t.map w ≫ eqToHom hO

theorem squareArrow_eq (e : F ⋙ t = s ⋙ F₀) (hO : t.obj O = O₀) (w : F.obj c ⟶ O) :
    squareArrow e hO w = eqToHom (Functor.congr_obj e c).symm ≫ t.map w ≫ eqToHom hO :=
  rfl

theorem squareArrow_comp (e : F ⋙ t = s ⋙ F₀) (hO : t.obj O = O₀) {c' : A} (x : c' ⟶ c)
    (w : F.obj c ⟶ O) :
    squareArrow e hO (F.map x ≫ w) = F₀.map (s.map x) ≫ squareArrow e hO w := by
  have h := Functor.congr_hom e x
  simp only [Functor.comp_map] at h
  simp [squareArrow, h]

/-- Images in squares compose. -/
theorem squareArrow_squareArrow (e : F ⋙ t = s ⋙ F₀) (hO : t.obj O = O₀)
    (e₁ : F₀ ⋙ t₁ = s₁ ⋙ F₁) (hO₁ : t₁.obj O₀ = O₁) (hs : s ⋙ s₁ = s₂) (ht : t ⋙ t₁ = t₂)
    (e₂ : F ⋙ t₂ = s₂ ⋙ F₁) (hO₂ : t₂.obj O = O₁) (w : F.obj c ⟶ O) :
    squareArrow e₁ hO₁ (squareArrow e hO w) =
      F₁.map (eqToHom (Functor.congr_obj hs c)) ≫ squareArrow e₂ hO₂ w := by
  subst hs ht hO hO₁
  simp [squareArrow, eqToHom_map]

/-- The image in the square of an identity. -/
theorem squareArrow_id {s t} (hs : s = 𝟭 A) (ht : t = 𝟭 A') (e : F ⋙ t = s ⋙ F) (hO : t.obj O = O)
    (w : F.obj c ⟶ O) :
    squareArrow e hO w = F.map (eqToHom (Functor.congr_obj hs c)) ≫ w := by
  subst hs ht
  simp [squareArrow]

/-- Arrows to the object of a couniversal arrow from all values of a fully faithful functor. -/
theorem bijective_of_essImage {T : A ⥤ A₀} [T.Full] [T.Faithful] {F : A₀ ⥤ A'} {M : A} {c c' : A₀}
    (i : T.obj M ≅ c) {w : F.obj c ⟶ O}
    (h : ∀ N, Function.Bijective fun x : N ⟶ M => F.map (T.map x ≫ i.hom) ≫ w)
    (hc' : T.essImage c') : Function.Bijective fun x : c' ⟶ c => F.map x ≫ w := by
  obtain ⟨N, ⟨j⟩⟩ := hc'
  have hT : Function.Bijective fun y : N ⟶ M => T.map y := ⟨T.map_injective, T.map_surjective⟩
  refine (Function.Bijective.of_comp_iff _
    ((j.homFromEquiv.trans i.homToEquiv).bijective.comp hT)).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun y => ?_))
    ((F.mapIso j).homFromEquiv.bijective.comp (h N))
  simp

end Squares

variable {C C' : Type*} [Category* C] [Category* C'] {H : Type*} [Group H]

/-- **An action of a group on arrows from the values of a functor** to an object, over functors that
the group indexes. -/
structure CoarrowAction (P : H → C ⥤ C) (hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)) (h₁ : P 1 = 𝟭 C)
    (F : C ⥤ C') (O : C') where
  /-- The action. -/
  pull (σ : H) {c : C} (w : F.obj c ⟶ O) : F.obj ((P σ).obj c) ⟶ O
  pull_comp (σ : H) {c c' : C} (x : c' ⟶ c) (w : F.obj c ⟶ O) :
    pull σ (F.map x ≫ w) = F.map ((P σ).map x) ≫ pull σ w
  pull_pull (σ τ : H) {c : C} (w : F.obj c ⟶ O) :
    pull σ (pull τ w) = F.map (eqToHom (Functor.congr_obj (hP σ τ) c)) ≫ pull (σ * τ) w
  pull_one {c : C} (w : F.obj c ⟶ O) :
    pull 1 w = F.map (eqToHom (Functor.congr_obj h₁ c)) ≫ w

namespace CoarrowAction

variable {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {h₁ : P 1 = 𝟭 C} {F : C ⥤ C'} {O : C'}

/-- The action in squares of functors that the group indexes. -/
@[simps]
def ofSquares {P' : H → C' ⥤ C'} (hP' : ∀ σ τ, P' τ ⋙ P' σ = P' (σ * τ)) (h₁' : P' 1 = 𝟭 C')
    (e : ∀ σ, F ⋙ P' σ = P σ ⋙ F) (hO : ∀ σ, (P' σ).obj O = O) : CoarrowAction P hP h₁ F O where
  pull σ _ := squareArrow (e σ) (hO σ)
  pull_comp σ := squareArrow_comp (e σ) (hO σ)
  pull_pull σ τ _ w := squareArrow_squareArrow (e τ) (hO τ) (e σ) (hO σ) (hP σ τ) (hP' σ τ)
    (e (σ * τ)) (hO (σ * τ)) w
  pull_one w := squareArrow_id h₁ h₁' (e 1) (hO 1) w

variable (a : CoarrowAction P hP h₁ F O) {c : C} {w : F.obj c ⟶ O}
  (hw : ∀ σ, Function.Bijective fun x : (P σ).obj c ⟶ c => F.map x ≫ w)

/-- The arrow from the image of an object with a couniversal arrow. -/
noncomputable def back (σ : H) : (P σ).obj c ⟶ c :=
  ((hw σ).2 (a.pull σ w)).choose

theorem map_back_comp (σ : H) : F.map (a.back hw σ) ≫ w = a.pull σ w :=
  ((hw σ).2 (a.pull σ w)).choose_spec

theorem map_back_back (σ τ : H) : (P σ).map (a.back hw τ) ≫ a.back hw σ =
    eqToHom (Functor.congr_obj (hP σ τ) c) ≫ a.back hw (σ * τ) := by
  have e := Functor.congr_obj (hP σ τ) c
  refine (cancel_epi (eqToHom e.symm)).1 ((hw (σ * τ)).1 ?_)
  simp only [Functor.map_comp, Category.assoc, a.map_back_comp, ← a.pull_comp, a.pull_pull]

theorem back_one : a.back hw 1 = eqToHom (Functor.congr_obj h₁ c) :=
  (hw 1).1 ((a.map_back_comp hw 1).trans (a.pull_one w))

theorem isIso_back (σ : H) : IsIso (a.back hw σ) := by
  have h₁ {σ : H} (h : σ = 1) : IsIso (a.back hw σ) := by
    subst h
    rw [a.back_one hw]
    infer_instance
  have h (σ : H) : IsIso ((P σ).map (a.back hw σ⁻¹) ≫ a.back hw σ) := by
    have := h₁ (mul_inv_cancel σ)
    rw [a.map_back_back hw]
    infer_instance
  have h' (σ : H) : IsSplitEpi (a.back hw σ) :=
    ⟨⟨⟨inv ((P σ).map (a.back hw σ⁻¹) ≫ a.back hw σ) ≫ (P σ).map (a.back hw σ⁻¹), by simp⟩⟩⟩
  have := h σ
  have := mono_of_mono ((P σ).map (a.back hw σ⁻¹)) (a.back hw σ)
  have := isIso_of_mono_of_isSplitEpi ((P σ).map (a.back hw σ⁻¹))
  exact IsIso.of_isIso_comp_left ((P σ).map (a.back hw σ⁻¹)) _

/-- The isomorphisms of the action on an object with a couniversal arrow. -/
noncomputable def move (σ : H) : c ≅ (P σ).obj c :=
  (@asIso _ _ _ _ (a.back hw σ) (a.isIso_back hw σ)).symm

/-- **The action keeps the couniversal arrow.** -/
theorem map_move_comp (σ : H) : F.map (a.move hw σ).hom ≫ a.pull σ w = w := by
  have := a.isIso_back hw
  rw [← a.map_back_comp hw σ, ← Category.assoc, ← Functor.map_comp]
  simp [move]

/-- **The action on an object with a couniversal arrow.** -/
@[simps]
noncomputable def actedObject : ActedObject P hP where
  obj := c
  move := a.move hw
  move_mul σ τ := by
    have := a.isIso_back hw
    have h := a.map_back_back hw σ τ
    simp only [move, restrictArrow, Iso.symm_hom, asIso_inv, Functor.map_inv]
    rw [IsIso.eq_inv_comp, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, h]

end CoarrowAction

end MainEquivalence
