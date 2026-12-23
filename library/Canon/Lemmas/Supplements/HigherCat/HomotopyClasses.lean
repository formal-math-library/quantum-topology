import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Homotopy classes of maps of simplicial sets as a category

Homotopy classes of maps compose, so simplicial sets with the homotopy classes of maps form a
category, in which a weak equivalence of Kan complexes is an isomorphism. The homotopy fibre product
of two maps of Kan complexes depends on their homotopy classes alone.

## Main definitions

* `Supplements.HoSSet`: simplicial sets, with the homotopy classes of maps as morphisms.
* `Supplements.HoSSet.functor`: the class of a map, as a functor.

## Main statements

* `Supplements.HoSSet.isIso_functor_map`: weak equivalences of Kan complexes are isomorphisms.
* `Supplements.samePullback_of_mk_eq`: homotopic maps have equivalent homotopy fibre products.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory HigherCat

noncomputable section

namespace Supplements

/-- Simplicial sets, as the objects of the category of homotopy classes of maps. -/
structure HoSSet where
  /-- The simplicial set. -/
  space : SSet.{u}

namespace HoSSet

/-- Composition of homotopy classes of maps. -/
def comp {X Y Z : SSet.{u}} (a : HomotopyClass X Y) (b : HomotopyClass Y Z) : HomotopyClass X Z :=
  Quot.lift (fun f => HomotopyClass.precomp f Z b) (fun _ _ h =>
    congrFun (HomotopyClass.precomp_eq_of_mk_eq (Quot.sound h) Z) b) a

instance : Category HoSSet.{u} where
  Hom X Y := HomotopyClass X.space Y.space
  id X := HomotopyClass.mk (𝟙 X.space)
  comp a b := comp a b
  id_comp a := by
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective a
    exact congrArg HomotopyClass.mk (Category.id_comp f)
  comp_id a := by
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective a
    exact congrArg HomotopyClass.mk (Category.comp_id f)
  assoc a b c := by
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective b
    obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (Category.assoc f g h)

/-- The homotopy class of a map, as a functor. -/
def functor : SSet.{u} ⥤ HoSSet.{u} where
  obj X := ⟨X⟩
  map f := HomotopyClass.mk f

/-- A weak equivalence of Kan complexes is invertible up to homotopy. -/
theorem isIso_functor_map {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) : IsIso (functor.map f) := by
  obtain ⟨g, h, h'⟩ := hf.exists_homotopyInverse
  exact ⟨HomotopyClass.mk g, h, h'⟩

/-- A weak equivalence of Kan complexes can be cancelled from the classes of composites. -/
theorem eq_of_comp_mk_eq {X Y Z : SSet.{u}} [SSet.KanComplex Y] [SSet.KanComplex Z] {f : Y ⟶ Z}
    (hf : IsWeakEquivalence f) {a b : HomotopyClass X Y}
    (h : comp a (HomotopyClass.mk f) = comp b (HomotopyClass.mk f)) : a = b := by
  have := isIso_functor_map hf
  exact (cancel_mono (Z := (⟨X⟩ : HoSSet)) (functor.map f)).1 h

end HoSSet

section Pullback

variable {X Y Z : SSet.{u}}

/-- The square of a homotopy fibre product commutes up to homotopy. -/
theorem mk_hoPullback_fst_comp (f : X ⟶ Z) (g : Y ⟶ Z) :
    HomotopyClass.mk (hoPullback.fst f g ≫ f) = HomotopyClass.mk (hoPullback.snd f g ≫ g) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h := (β_ _ _).hom ≫ MonoidalClosed.uncurry (hoPullback.path f g), h₀ := ?_, h₁ := ?_,
      rel := ?_ }
  · rw [hoPullback.condition₀, pathSpace.comp_ev, ← Category.assoc]
    congr 1
  · rw [hoPullback.condition₁, pathSpace.comp_ev, ← Category.assoc]
    congr 1
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Two maps to `Z` have equivalent homotopy fibre products with `g`, over both factors up to
homotopy. -/
def SamePullback (g : Y ⟶ Z) (f f' : X ⟶ Z) : Prop :=
  ∃ φ : hoPullback f g ⟶ hoPullback f' g, IsWeakEquivalence φ ∧
    HomotopyClass.mk (φ ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst f g) ∧
    HomotopyClass.mk (φ ≫ hoPullback.snd _ _) = HomotopyClass.mk (hoPullback.snd f g)

/-- Equivalences of homotopy fibre products compose. -/
theorem SamePullback.trans {g : Y ⟶ Z} {f f' f'' : X ⟶ Z} (h : SamePullback g f f')
    (h' : SamePullback g f' f'') : SamePullback g f f'' := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := h
  obtain ⟨ψ, hψ, k₁, k₂⟩ := h'
  refine ⟨φ ≫ ψ, hφ.comp hψ, ?_, ?_⟩
  · rw [Category.assoc, HomotopyClass.mk_comp_congr_right φ k₁, h₁]
  · rw [Category.assoc, HomotopyClass.mk_comp_congr_right φ k₂, h₂]

/-- Two homotopy fibre products under a common Kan complex are equivalent, as an equivalence of Kan
complexes has an inverse up to homotopy. -/
theorem SamePullback.of_roof [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] {g : Y ⟶ Z}
    {f f' : X ⟶ Z} {W : SSet.{u}} [SSet.KanComplex W] {a : W ⟶ hoPullback f g}
    {b : W ⟶ hoPullback f' g} (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (h₁ : HomotopyClass.mk (b ≫ hoPullback.fst _ _) = HomotopyClass.mk (a ≫ hoPullback.fst _ _))
    (h₂ : HomotopyClass.mk (b ≫ hoPullback.snd _ _) = HomotopyClass.mk (a ≫ hoPullback.snd _ _)) :
    SamePullback g f f' := by
  have := kanComplex_hoPullback f g
  obtain ⟨c, hc, hc'⟩ := ha.exists_homotopyInverse
  refine ⟨c ≫ b, (isWeakEquivalence_of_homotopyInverse c a hc' hc).comp hb, ?_, ?_⟩
  · rw [Category.assoc, HomotopyClass.mk_comp_congr_right c h₁, ← Category.assoc,
      HomotopyClass.mk_comp_congr_left hc', Category.id_comp]
  · rw [Category.assoc, HomotopyClass.mk_comp_congr_right c h₂, ← Category.assoc,
      HomotopyClass.mk_comp_congr_left hc', Category.id_comp]

/-- **Homotopic maps have equivalent homotopy fibre products**, over both factors up to homotopy. -/
theorem samePullback_of_mk_eq [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    {f f' : X ⟶ Z} (h : HomotopyClass.mk f = HomotopyClass.mk f') (g : Y ⟶ Z) :
    SamePullback g f f' := by
  replace h := HomotopyClass.mk_eq_mk_iff.1 h
  induction h with
  | refl f => exact ⟨𝟙 _, isWeakEquivalence_id _, by simp, by simp⟩
  | symm f f' h ih =>
    obtain ⟨φ, hφ, h₁, h₂⟩ := ih
    have := kanComplex_hoPullback f g
    exact .of_roof hφ (isWeakEquivalence_id _) (by simpa using h₁.symm) (by simpa using h₂.symm)
  | trans f f' f'' h h' ih ih' => exact ih.trans ih'
  | rel f f' H =>
    obtain ⟨H⟩ := H
    let γ : X ⟶ pathSpace Z := MonoidalClosed.curry ((β_ _ _).hom ≫ H.h)
    have h₀ : γ ≫ pathSpace.ev Z 0 = f := by
      refine (pathSpace.comp_ev γ 0).trans (.trans ?_ H.h₀)
      rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
      congr 1
    have h₁ : γ ≫ pathSpace.ev Z 1 = f' := by
      refine (pathSpace.comp_ev γ 1).trans (.trans ?_ H.h₁)
      rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
      congr 1
    have := kanComplex_pathSpace Z
    have := kanComplex_hoPullback γ (g ≫ pathSpace.const Z)
    have w (i : Fin 2) (k : X ⟶ Z) (hk : γ ≫ pathSpace.ev Z i = k) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := γ) (g := g ≫ pathSpace.const Z)
        (f' := k) (g' := g) (isWeakEquivalence_id _) (isWeakEquivalence_id _)
        (isWeakEquivalence_pathSpace_ev Z i) (by simpa using hk) (by simp [pathSpace.const_ev])
    exact .of_roof (w 0 f h₀) (w 1 f' h₁) (by simp) (by simp)

end Pullback

end Supplements
