import Canon.Lemmas.MainEquivalence.DegreeParts.ComparedArrows

/-!
# Images and descent of arrows that compare

Arrows `ω` from an image of `x` to one of `y` may compare arrows `w` and `β` from values of functors
at `x` and `y`, so that `w` is `ω` followed by `β`.  Images of such arrows in cubes of functors
compare the images of `w` and `β`.  If an arrow becomes such an arrow after a faithful functor, then
it compares, too.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.40.

## Main results

* `MainEquivalence.map_changeArrow_comp_squareArrow`: images.
* `MainEquivalence.map_comp_squareArrow_of_restrictArrow_eq`: descent.
-/

open CategoryTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

section Change

variable {A A' B B' C C' Y Y' Z Z' C₁ C₁' : Type*} [Category* A] [Category* A'] [Category* B]
  [Category* B'] [Category* C] [Category* C'] [Category* Y] [Category* Y'] [Category* Z]
  [Category* Z'] [Category* C₁] [Category* C₁'] {F : A ⥤ A'} {G : B ⥤ B'} {K : C ⥤ C'}
  {FY : Y ⥤ Y'} {FZ : Z ⥤ Z'} {FC : C₁ ⥤ C₁'} {t : A ⥤ B} {t' : A' ⥤ B'} {s : C ⥤ B}
  {s' : C' ⥤ B'} {E : B ⥤ Z} {E' : B' ⥤ Z'} {t₁ : A ⥤ Y} {t₁' : A' ⥤ Y'} {t₂ : Y ⥤ Z}
  {t₂' : Y' ⥤ Z'} {s₁ : C ⥤ C₁} {s₁' : C' ⥤ C₁'} {s₂ : C₁ ⥤ Z} {s₂' : C₁' ⥤ Z'} {x : A} {y : C}
  {OA : A'} {OB : B'} {OC : C'} {OY : Y'} {OZ : Z'} {OC₁ : C₁'}

/-- **Images of arrows that compare** two arrows from the values of functors compare the images. -/
theorem map_changeArrow_comp_squareArrow (et : F ⋙ t' = t ⋙ G) (ht : t'.obj OA = OB)
    {w : F.obj x ⟶ OA} (es : K ⋙ s' = s ⋙ G) (hs : s'.obj OC = OB) {β : K.obj y ⟶ OC}
    {ω : t.obj x ⟶ s.obj y} (h : G.map ω ≫ squareArrow es hs β = squareArrow et ht w)
    (eE : G ⋙ E' = E ⋙ FZ) (hE : E'.obj OB = OZ) (kt : t ⋙ E = t₁ ⋙ t₂) (kt' : t' ⋙ E' = t₁' ⋙ t₂')
    (ks : s ⋙ E = s₁ ⋙ s₂) (ks' : s' ⋙ E' = s₁' ⋙ s₂') (e₁ : F ⋙ t₁' = t₁ ⋙ FY)
    (h₁ : t₁'.obj OA = OY) (e₂ : FY ⋙ t₂' = t₂ ⋙ FZ) (h₂ : t₂'.obj OY = OZ)
    (e₃ : K ⋙ s₁' = s₁ ⋙ FC) (h₃ : s₁'.obj OC = OC₁) (e₄ : FC ⋙ s₂' = s₂ ⋙ FZ)
    (h₄ : s₂'.obj OC₁ = OZ) :
    FZ.map (changeArrow E kt ks ω) ≫ squareArrow e₄ h₄ (squareArrow e₃ h₃ β) =
      squareArrow e₂ h₂ (squareArrow e₁ h₁ w) := by
  have e₅ : F ⋙ t' ⋙ E' = (t ⋙ E) ⋙ FZ := by
    rw [← Functor.assoc, et, Functor.assoc, eE, Functor.assoc]
  have e₆ : K ⋙ s' ⋙ E' = (s ⋙ E) ⋙ FZ := by
    rw [← Functor.assoc, es, Functor.assoc, eE, Functor.assoc]
  have h₅ : (t' ⋙ E').obj OA = OZ := by rw [Functor.comp_obj, ht, hE]
  have h₆ : (s' ⋙ E').obj OC = OZ := by rw [Functor.comp_obj, hs, hE]
  have h' := congrArg (squareArrow eE hE) h
  rw [squareArrow_comp, squareArrow_squareArrow es hs eE hE rfl rfl e₆ h₆,
    squareArrow_squareArrow et ht eE hE rfl rfl e₅ h₅] at h'
  rw [squareArrow_squareArrow e₃ h₃ e₄ h₄ ks.symm ks'.symm e₆ h₆,
    squareArrow_squareArrow e₁ h₁ e₂ h₂ kt.symm kt'.symm e₅ h₅, changeArrow]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  rw [← h', ← Category.assoc, ← Functor.map_comp]
  simp

end Change

section Descend

variable {S S' T T' R R' M M' : Type*} [Category* S] [Category* S'] [Category* T] [Category* T']
  [Category* R] [Category* R'] [Category* M] [Category* M'] {L : S ⥤ S'} {LT : T ⥤ T'} {LR : R ⥤ R'}
  {LM : M ⥤ M'} {pT : S ⥤ T} {pT' : S' ⥤ T'} {pR : S ⥤ R} {pR' : S' ⥤ R'} {q : T ⥤ M} {q' : T' ⥤ M'}
  {s : R ⥤ M} {s' : R' ⥤ M'} {qM : S ⥤ M} {qM' : S' ⥤ M'} {O : S'} {OT : T'} {OR : R'} {OM : M'}
  (hT : pT ⋙ q = qM) (hT' : pT' ⋙ q' = qM') (hR : pR ⋙ s = qM) (hR' : pR' ⋙ s' = qM')
  (eT : L ⋙ pT' = pT ⋙ LT) (oT : pT'.obj O = OT) (eR : L ⋙ pR' = pR ⋙ LR) (oR : pR'.obj O = OR)
  (eq : LT ⋙ q' = q ⋙ LM) (oq : q'.obj OT = OM) (es : LR ⋙ s' = s ⋙ LM) (os : s'.obj OR = OM)
  {N : S} {α : L.obj N ⟶ O} {b : R} {β : LR.obj b ⟶ OR} {θ : b ⟶ pR.obj N} {c : T}
  {w : LT.obj c ⟶ OT} {x : q.obj c ⟶ s.obj b} {t : c ⟶ pT.obj N}

include hT' hR' in
/-- **Descent** of arrows that compare. -/
theorem map_comp_squareArrow_of_restrictArrow_eq [q'.Faithful]
    (hθ : LR.map θ ≫ squareArrow eR oR α = β)
    (hx : LM.map x ≫ squareArrow es os β = squareArrow eq oq w)
    (ht : x ≫ restrictArrow s hR θ = restrictArrow q hT t) :
    LT.map t ≫ squareArrow eT oT α = w := by
  have hi : Function.Injective fun w : LT.obj c ⟶ OT => squareArrow eq oq w := fun w w' h =>
    q'.map_injective ((cancel_mono (eqToHom oq)).1 ((cancel_epi _).1 h))
  have eM : L ⋙ qM' = qM ⋙ LM := by
    rw [← hT', ← Functor.assoc, eT, Functor.assoc, eq, ← Functor.assoc, hT]
  have oM : qM'.obj O = OM := by rw [← hT', Functor.comp_obj, oT, oq]
  refine hi ?_
  have h := congrArg LM.map ht
  simp only [restrictArrow, Functor.map_comp] at h
  simp only [squareArrow_comp, squareArrow_squareArrow eT oT eq oq hT hT' eM oM]
  rw [← hx, ← hθ, squareArrow_comp, squareArrow_squareArrow eR oR es os hR hR' eM oM,
    ← Category.assoc, ← h]
  simp only [Category.assoc]

end Descend

section ChangeDescend

variable {A A' B B' C C' Y Y' Z Z' C₁ C₁' S S' : Type*} [Category* A] [Category* A'] [Category* B]
  [Category* B'] [Category* C] [Category* C'] [Category* Y] [Category* Y'] [Category* Z]
  [Category* Z'] [Category* C₁] [Category* C₁'] [Category* S] [Category* S'] {F : A ⥤ A'}
  {G : B ⥤ B'} {K : C ⥤ C'} {FY : Y ⥤ Y'} {FZ : Z ⥤ Z'} {FC : C₁ ⥤ C₁'} {t : A ⥤ B} {t' : A' ⥤ B'}
  {s : C ⥤ B} {s' : C' ⥤ B'} {E : B ⥤ Z} {E' : B' ⥤ Z'} {t₁ : A ⥤ Y} {t₁' : A' ⥤ Y'} {t₂ : Y ⥤ Z}
  {t₂' : Y' ⥤ Z'} {s₁ : C ⥤ C₁} {s₁' : C' ⥤ C₁'} {s₂ : C₁ ⥤ Z} {s₂' : C₁' ⥤ Z'} {x : A} {y : C}
  {OA : A'} {OB : B'} {OC : C'} {OY : Y'} {OZ : Z'} {OC₁ : C₁'}

/-- **Descent of arrows that compare** along a faithful functor. -/
theorem map_comp_squareArrow_of_changeArrow_comp [t₂'.Faithful] (et : F ⋙ t' = t ⋙ G)
    (ht : t'.obj OA = OB) {w : F.obj x ⟶ OA} (es : K ⋙ s' = s ⋙ G) (hs : s'.obj OC = OB)
    {β : K.obj y ⟶ OC} {ω : t.obj x ⟶ s.obj y}
    (h : G.map ω ≫ squareArrow es hs β = squareArrow et ht w)
    (eE : G ⋙ E' = E ⋙ FZ) (hE : E'.obj OB = OZ) (kt : t ⋙ E = t₁ ⋙ t₂) (kt' : t' ⋙ E' = t₁' ⋙ t₂')
    (ks : s ⋙ E = s₁ ⋙ s₂) (ks' : s' ⋙ E' = s₁' ⋙ s₂') (e₁ : F ⋙ t₁' = t₁ ⋙ FY)
    (h₁ : t₁'.obj OA = OY) (e₂ : FY ⋙ t₂' = t₂ ⋙ FZ) (h₂ : t₂'.obj OY = OZ)
    (e₃ : K ⋙ s₁' = s₁ ⋙ FC) (h₃ : s₁'.obj OC = OC₁) (e₄ : FC ⋙ s₂' = s₂ ⋙ FZ)
    (h₄ : s₂'.obj OC₁ = OZ) {L : S ⥤ S'} {p : S ⥤ Y} {p' : S' ⥤ Y'} {q : S ⥤ C₁} {q' : S' ⥤ C₁'}
    {r : S ⥤ Z} {r' : S' ⥤ Z'} (hp : p ⋙ t₂ = r) (hp' : p' ⋙ t₂' = r') (hq : q ⋙ s₂ = r)
    (hq' : q' ⋙ s₂' = r') (ep : L ⋙ p' = p ⋙ FY) (eq : L ⋙ q' = q ⋙ FC) {O : S'}
    (hO : p'.obj O = OY) (hO' : q'.obj O = OC₁) {N : S} {α : L.obj N ⟶ O}
    {θ : s₁.obj y ⟶ q.obj N} {τ : t₁.obj x ⟶ p.obj N}
    (hθ : FC.map θ ≫ squareArrow eq hO' α = squareArrow e₃ h₃ β)
    (hτ : changeArrow E kt ks ω ≫ restrictArrow s₂ hq θ = restrictArrow t₂ hp τ) :
    FY.map τ ≫ squareArrow ep hO α = squareArrow e₁ h₁ w :=
  map_comp_squareArrow_of_restrictArrow_eq hp hp' hq hq' ep hO eq hO' e₂ h₂ e₄ h₄ hθ
    (map_changeArrow_comp_squareArrow et ht es hs h eE hE kt kt' ks ks' e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄) hτ

end ChangeDescend

end MainEquivalence
