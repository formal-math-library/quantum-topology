import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants

/-!
# Arrows that respect actions

A group acts on objects of several categories, and functors between them respect the action.  An
arrow that respects it carries one action on arrows to the other.  So the actions on the targets of
two universal arrows agree when a functor carries one target to the other and arrows that respect
the actions relate the two universal arrows.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30; Perrone, Notes on Category Theory with examples from basic mathematics,
arXiv:1912.10642; Hoskins, Moduli problems and geometric invariant theory, Definition 3.5.

## Main results

* `SatakeTheory.MainEquivalence.ActedObject.act_comp_of_equivariant`: arrows that respect the actions.
* `SatakeTheory.MainEquivalence.ActedObject.move_eq_map`: the actions on the targets.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A B C D E G : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
  [Category* G] {H : Type*} [Group H] {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}
  {O : H → D ⥤ D} {hO : ∀ σ τ, O τ ⋙ O σ = O (σ * τ)} {Q : H → E ⥤ E}
  {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}

namespace ActedObject

/-- The action on arrows after an arrow that respects the actions. -/
theorem act_comp_of_equivariant (c c' : ActedObject P hP) {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s)
    {θ : c.obj ⟶ c'.obj} {σ : H} (hθ : (c.move σ).hom ≫ (P σ).map θ = θ ≫ (c'.move σ).hom) {X : A}
    (x : c'.obj ⟶ s.obj X) :
    (c.onArrows hs).act σ (θ ≫ x) = θ ≫ (c'.onArrows hs).act σ x := by
  simp [onArrows, restrictArrow, reassoc_of% hθ]

variable (c : ActedObject P hP) (c' : ActedObject O hO) {r : C ⥤ D} {v : D ⥤ E} {p : C ⥤ E}
  (h : r ⋙ v = p) (hv : ∀ σ, O σ ⋙ v = v ⋙ Q σ) (hp : ∀ σ, P σ ⋙ p = p ⋙ Q σ)
  {a : r.obj c.obj ⟶ c'.obj} {e : ∀ σ, r.obj ((P σ).obj c.obj) = (O σ).obj (r.obj c.obj)}
  (ha : ∀ σ, r.map (c.move σ).hom ≫ eqToHom (e σ) ≫ (O σ).map a = a ≫ (c'.move σ).hom)
  {e₁ : p.obj c.obj = v.obj (r.obj c.obj)}

include h ha

/-- Images of arrows that respect the actions. -/
theorem map_equivariant (σ : H) :
    ((c.map p (hQ := hQ) hp).move σ).hom ≫ (Q σ).map (eqToHom e₁ ≫ v.map a) =
      (eqToHom e₁ ≫ v.map a) ≫ ((c'.map v (hQ := hQ) hv).move σ).hom := by
  subst h
  have h₁ := Functor.congr_hom (hv σ) a
  have h₂ := congrArg v.map (ha σ)
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at h₁ h₂
  simp only [map, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.comp_map, Category.assoc,
    eqToHom_refl, Category.id_comp]
  rw [← reassoc_of% h₂, h₁]
  simp

variable {f : A ⥤ C} (hf : ∀ σ, f ⋙ P σ = f) {g : A ⥤ B} {u : B ⥤ E} (hu : ∀ σ, u ⋙ Q σ = u)
  {K : G ⥤ B} {Θ : G ⥤ A} (ε : Θ ⋙ g ⟶ K) (w : f ⋙ p = g ⋙ u) {X : G}

include hp hu w in
/-- **Actions on the targets of universal arrows**: if a universal arrow `t` to `f (Θ X)` becomes,
after `ε`, a universal arrow `y` to `u (K X)`, then the action on `Θ X` is the image of that
on `X`. -/
theorem move_eq_map {y : v.obj c'.obj ⟶ (K ⋙ u).obj X} (hy : (K ⋙ u).IsUniversalArrowTo y)
    {t : c.obj ⟶ f.obj (Θ.obj X)} (ht : f.IsUniversalArrowTo t)
    {e₂ : p.obj (f.obj (Θ.obj X)) = u.obj (g.obj (Θ.obj X))}
    (hty : p.map t ≫ eqToHom e₂ ≫ u.map (ε.app X) = (eqToHom e₁ ≫ v.map a) ≫ y)
    (hε : Function.Injective fun x : c.obj ⟶ f.obj (Θ.obj X) =>
      p.map x ≫ eqToHom e₂ ≫ u.map (ε.app X))
    (hK : ∀ σ, (K ⋙ u) ⋙ Q σ = K ⋙ u) (σ : H) :
    (c.onArrows hf).move ht σ = Θ.map (((c'.map v (hQ := hQ) hv).onArrows hK).move hy σ) := by
  refine (ht _).1 (hε ?_)
  dsimp only
  rw [(c.onArrows hf).comp_move ht]
  have h₁ (x : c.obj ⟶ f.obj (Θ.obj X)) : p.map x ≫ eqToHom e₂ ≫ u.map (ε.app X) =
    squareArrow w x ≫ u.map (ε.app X) := (Category.assoc _ _ _).symm
  have h₂ (m : X ⟶ X) : p.map (t ≫ f.map (Θ.map m)) ≫ eqToHom e₂ ≫ u.map (ε.app X) =
      (eqToHom e₁ ≫ v.map a) ≫ y ≫ (K ⋙ u).map m := by
    have h₃ := Functor.congr_hom w (Θ.map m)
    have h₄ := congrArg u.map (ε.naturality m)
    simp only [Functor.comp_map, Functor.map_comp] at h₃ h₄
    refine Eq.trans ?_ ((congrArg (· ≫ u.map (K.map m)) hty).trans (Category.assoc _ _ _))
    simp only [Functor.map_comp, h₃, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, h₄]
  refine Eq.trans ?_ ((h₂ _).trans (congrArg ((eqToHom e₁ ≫ v.map a) ≫ ·)
    (((c'.map v (hQ := hQ) hv).onArrows hK).comp_move hy σ))).symm
  rw [h₁, ← c.act_squareArrow w (hQ := hQ) hp hf hu σ t]
  refine ((((c.map p (hQ := hQ) hp).onArrows hu).act_comp σ _ (ε.app X)).symm.trans
    (congrArg _ ((h₁ t).symm.trans hty))).trans ?_
  exact act_comp_of_equivariant (c.map p (hQ := hQ) hp) (c'.map v (hQ := hQ) hv) hu
    (θ := eqToHom e₁ ≫ v.map a) (c.map_equivariant c' h hv hp ha σ) (X := K.obj X) y

end ActedObject

end SatakeTheory.MainEquivalence
