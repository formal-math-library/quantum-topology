import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic

/-!
# Sections of the evaluations and bimodule sections of the multiplication

A morphism `m ⟶ U m ⊙ₗ g` lifts morphisms `X ⊙ₗ m ⟶ n` along the evaluation at `n`. A section of
the evaluation at `g` that is compatible with the module structures gives a section of the
multiplication of `U g` that is a map of bimodules, as soon as the lineators are invertible.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace Canon.InternalEnd

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)

/-- The lift of `e : X ⊙ₗ m ⟶ n` given by `d : m ⟶ U m ⊙ₗ g`. -/
def liftAlong {X : A} {m n : N} (d : m ⟶ U.obj m ⊙ₗ g) (e : X ⊙ₗ m ⟶ n) :
    X ⊙ₗ m ⟶ U.obj n ⊙ₗ g :=
  X ⊴ₗ d ≫ (αₗ X (U.obj m) g).inv ≫ (tau adj X m ≫ U.map e) ⊵ₗ g

lemma liftAlong_map {X : A} {m n n' : N} (d : m ⟶ U.obj m ⊙ₗ g) (e : X ⊙ₗ m ⟶ n) (u : n ⟶ n') :
    liftAlong adj d e ≫ U.map u ⊵ₗ g = liftAlong adj d (e ≫ u) := by
  simp [liftAlong]

lemma liftAlong_ev {X : A} {m n : N} (d : m ⟶ U.obj m ⊙ₗ g) (hd : d ≫ ev adj m = 𝟙 m)
    (e : X ⊙ₗ m ⟶ n) : liftAlong adj d e ≫ ev adj n = e := by
  simp only [liftAlong, MonoidalLeftAction.comp_actionHomLeft, Category.assoc, map_ev, tau_ev_assoc,
    Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, hd,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp]

lemma actionHomRight_comp_liftAlong {X : A} {m m' n : N} (u : m ⟶ m')
    {d : m ⟶ U.obj m ⊙ₗ g} {d' : m' ⟶ U.obj m' ⊙ₗ g} (h : u ≫ d' = d ≫ U.map u ⊵ₗ g)
    (e : X ⊙ₗ m' ⟶ n) : X ⊴ₗ u ≫ liftAlong adj d' e = liftAlong adj d (X ⊴ₗ u ≫ e) := by
  have h' : X ⊴ₗ U.map u ⊵ₗ g ≫ (αₗ X (U.obj m') g).inv =
      (αₗ X (U.obj m) g).inv ≫ (X ◁ U.map u) ⊵ₗ g := by simp
  simp only [liftAlong]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, h, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, reassoc_of% h', ← MonoidalLeftAction.comp_actionHomLeft, ← Category.assoc
      (X ◁ U.map u), tau_naturality_right, Category.assoc, ← U.map_comp]

lemma actionHomLeft_comp_liftAlong {X Y : A} {m n : N} (v : X ⟶ Y) (d : m ⟶ U.obj m ⊙ₗ g)
    (e : Y ⊙ₗ m ⟶ n) : v ⊵ₗ m ≫ liftAlong adj d e = liftAlong adj d (v ⊵ₗ m ≫ e) := by
  have h' : v ⊵ₗ (U.obj m ⊙ₗ g) ≫ (αₗ Y (U.obj m) g).inv =
      (αₗ X (U.obj m) g).inv ≫ (v ▷ U.obj m) ⊵ₗ g := by simp
  simp only [liftAlong]
  rw [← MonoidalLeftAction.action_exchange_assoc, reassoc_of% h',
    ← MonoidalLeftAction.comp_actionHomLeft, ← Category.assoc (v ▷ U.obj m), tau_naturality_left,
    Category.assoc, ← U.map_comp]

lemma actionHomRight_liftAlong {X c : A} {m n : N} (d : m ⟶ U.obj m ⊙ₗ g) (e : X ⊙ₗ m ⟶ n) :
    c ⊴ₗ liftAlong adj d e ≫ (αₗ c (U.obj n) g).inv ≫ tau adj c n ⊵ₗ g =
      (αₗ c X m).inv ≫ liftAlong adj d ((αₗ c X m).hom ≫ c ⊴ₗ e) := by
  have h₁ : (αₗ c X m).inv ≫ (c ⊗ X) ⊴ₗ d =
      c ⊴ₗ (X ⊴ₗ d) ≫ (αₗ c X (U.obj m ⊙ₗ g)).inv := by simp
  have h₂ : c ⊴ₗ (αₗ X (U.obj m) g).inv ≫ (αₗ c (X ⊗ U.obj m) g).inv =
      (αₗ c X (U.obj m ⊙ₗ g)).inv ≫ (αₗ (c ⊗ X) (U.obj m) g).inv ≫
        (α_ c X (U.obj m)).hom ⊵ₗ g := by
    rw [← cancel_epi (c ⊴ₗ (αₗ X (U.obj m) g).hom),
      MonoidalLeftAction.actionHomRight_hom_inv_assoc,
      ← cancel_epi (αₗ c (X ⊗ U.obj m) g).hom, Iso.hom_inv_id,
      ← cancel_epi ((α_ c X (U.obj m)).hom ⊵ₗ g),
      MonoidalLeftAction.associator_actionHom_assoc]
    simp
  have h₃ : c ⊴ₗ (tau adj X m ≫ U.map e) ⊵ₗ g ≫ (αₗ c (U.obj n) g).inv =
      (αₗ c (X ⊗ U.obj m) g).inv ≫ (c ◁ (tau adj X m ≫ U.map e)) ⊵ₗ g := by simp
  simp only [liftAlong, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₃, reassoc_of% h₂,
    ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, tau_naturality_right,
    ← reassoc_of% (tau_assoc adj c X m), ← U.map_comp]

variable [∀ c n, IsIso (tau adj c n)]

/-- The comultiplication given by a section of the evaluation at `g`. -/
noncomputable def comulOfSection (σ : g ⟶ U.obj g ⊙ₗ g) : U.obj g ⟶ U.obj g ⊗ U.obj g :=
  U.map σ ≫ inv (tau adj (U.obj g) g)

@[reassoc]
lemma comulOfSection_tau (σ : g ⟶ U.obj g ⊙ₗ g) :
    comulOfSection adj σ ≫ tau adj (U.obj g) g = U.map σ := by
  simp [comulOfSection]

variable {σ : g ⟶ U.obj g ⊙ₗ g} (hσ : σ ≫ ev adj g = 𝟙 g)
  (hev : ev adj g ≫ σ =
    U.obj g ⊴ₗ σ ≫ (αₗ (U.obj g) (U.obj g) g).inv ≫ act adj g ⊵ₗ g)

include hσ in
lemma comulOfSection_act : comulOfSection adj σ ≫ act adj g = 𝟙 _ := by
  rw [act, comulOfSection_tau_assoc, ← U.map_comp, hσ, U.map_id]

include hev in
lemma act_comulOfSection_left : act adj g ≫ comulOfSection adj σ =
    U.obj g ◁ comulOfSection adj σ ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g := by
  rw [← cancel_mono (tau adj (U.obj g) g)]
  simp only [Category.assoc, comulOfSection_tau]
  rw [tau_naturality_left]
  have h : (α_ (U.obj g) (U.obj g) (U.obj g)).inv ≫ tau adj (U.obj g ⊗ U.obj g) g =
      U.obj g ◁ tau adj (U.obj g) g ≫ tau adj (U.obj g) (U.obj g ⊙ₗ g) ≫
        U.map (αₗ _ _ g).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (tau_assoc adj), ← U.map_comp]
    simp
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, comulOfSection_tau,
    reassoc_of% (tau_naturality_right adj (U.obj g) σ), ← U.map_comp, ← U.map_comp, ← hev,
    U.map_comp, act, Category.assoc]

lemma act_comulOfSection_right : act adj g ≫ comulOfSection adj σ =
    comulOfSection adj σ ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ act adj g := by
  rw [← cancel_mono (tau adj (U.obj g) g)]
  simp only [Category.assoc, comulOfSection_tau]
  conv_rhs => rw [act, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    tau_naturality_right, ← reassoc_of% (tau_assoc adj),
    reassoc_of% (tau_naturality_left adj (comulOfSection adj σ) g), ← U.map_comp, ← U.map_comp]
  have h : comulOfSection adj σ ⊵ₗ g ≫ (αₗ (U.obj g) (U.obj g) g).hom ≫
      U.obj g ⊴ₗ ev adj g = ev adj g ≫ σ := by
    rw [← tau_ev, ← MonoidalLeftAction.comp_actionHomLeft_assoc, comulOfSection_tau, map_ev]
  rw [h, U.map_comp, act, Category.assoc]

end Canon.InternalEnd
