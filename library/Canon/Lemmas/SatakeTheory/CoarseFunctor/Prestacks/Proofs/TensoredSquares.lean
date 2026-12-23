import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Tensored arrows in squares

An arrow to a pullback, tensored with a pulled back object, is again an arrow to a pullback.  In a
square of monoidal functors the image of a tensored arrow is the tensored image, so one is universal
when the other is.  For sheaves on prestacks this applies to strict squares of maps.

## Main results

* `SatakeTheory.isUniversalArrowTo_map_tensor_iff`: images of tensored arrows.
* `SatakeTheory.exists_sheafArrow`: arrows of monoidal homotopy categories as arrows of sheaves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsSpectral Opposite

namespace SatakeTheory

section Abstract

variable {W C W' C' : Type*} [Category* W] [Category* C] [Category* W']
  [Category* C'] [MonoidalCategory W] [MonoidalCategory C] [MonoidalCategory W']
  [MonoidalCategory C'] {B : W ⥤ C} [B.LaxMonoidal] {Γ : C ⥤ C'} {Ω : W ⥤ W'}
  {B' : W' ⥤ C'} [B'.LaxMonoidal]

/-- The image of a tensored arrow is the tensored image. -/
theorem map_whiskerRight_comp_μ [Γ.LaxMonoidal] [Ω.LaxMonoidal]
    (s : B ⋙ Γ ⟶ Ω ⋙ B') [NatTrans.IsMonoidal s] {A : C} {N : W} (θ : A ⟶ B.obj N) (K : W) :
    μ Γ A (B.obj K) ≫ Γ.map (θ ▷ B.obj K ≫ μ B N K) ≫ s.app (N ⊗ K) =
      Γ.obj A ◁ s.app K ≫ ((Γ.map θ ≫ s.app N) ▷ B'.obj (Ω.obj K) ≫
        μ B' (Ω.obj N) (Ω.obj K)) ≫ B'.map (μ Ω N K) := by
  have h := NatTrans.IsMonoidal.tensor (τ := s) N K
  simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_μ, Category.assoc] at h
  rw [Functor.map_comp, Category.assoc, ← μ_natural_left_assoc, h, tensorHom_def']
  simp [whisker_exchange_assoc]

/-- **The image of a tensored arrow in a square of monoidal functors** is universal when the
tensored image is. -/
theorem isUniversalArrowTo_map_tensor_iff [Γ.Monoidal] [Ω.Monoidal] (s : B ⋙ Γ ≅ Ω ⋙ B')
    [NatTrans.IsMonoidal s.hom] {A : C} {N : W} (θ : A ⟶ B.obj N) (K : W) :
    B'.IsUniversalArrowTo (Γ.map (θ ▷ B.obj K ≫ μ B N K) ≫ s.hom.app (N ⊗ K)) ↔
      B'.IsUniversalArrowTo ((Γ.map θ ≫ s.hom.app N) ▷ B'.obj (Ω.obj K) ≫
        μ B' (Ω.obj N) (Ω.obj K)) :=
  (Functor.IsUniversalArrowTo.precomp_iff (μ Γ A (B.obj K)) _).symm.trans ((iff_of_eq
    (congrArg B'.IsUniversalArrowTo (map_whiskerRight_comp_μ s.hom θ K))).trans
      ((Functor.IsUniversalArrowTo.precomp_iff _ _).trans
        (Functor.IsUniversalArrowTo.postcomp_iff _ _)))

/-- Universality of a tensored arrow depends on the arrow and on the other factor up to
isomorphism. -/
theorem isUniversalArrowTo_tensor_of_iso {A A' : C} {N N' : W} (hA : A = A') (hN : N = N')
    {θ : A ⟶ B.obj N} {θ' : A' ⟶ B.obj N'} (hθ : HEq θ θ') {K K' : W} (i : K ≅ K')
    (h : B.IsUniversalArrowTo (θ ▷ B.obj K ≫ μ B N K)) :
    B.IsUniversalArrowTo (θ' ▷ B.obj K' ≫ μ B N' K') := by
  subst hA hN
  obtain rfl := eq_of_heq hθ
  have e : (A ◁ B.map i.hom) ≫ θ ▷ B.obj K' ≫ μ B N K' =
      (θ ▷ B.obj K ≫ μ B N K) ≫ B.map (N ◁ i.hom) := by
    rw [whisker_exchange_assoc, μ_natural_right, Category.assoc]
  exact (Functor.IsUniversalArrowTo.precomp_iff (A ◁ B.map i.hom) _).1
    (e ▸ (Functor.IsUniversalArrowTo.postcomp_iff (N ◁ i.hom) _).2 h)

end Abstract

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}

/-- An arrow of monoidal homotopy categories to a pullback comes from one of sheaves that is
universal after the same squares. -/
theorem exists_sheafArrow {A : sheafColours X} {R : sheafColours Y}
    (θ : A ⟶ (colourPullback f).obj R) :
    ∃ (M : qcohHo.obj (op X)) (N : qcohHo.obj (op Y)) (η : M ⟶ (sheafPullback f).obj N),
      ((sheafPullback f).IsUniversalArrowTo η ↔ (colourPullback f).IsUniversalArrowTo θ) ∧
      ∀ {X' Y' : Prestack k} {a : X' ⟶ X} {b : X' ⟶ Y'} {g : Y' ⟶ Y} (w : a ≫ f = b ≫ g),
        IsKeptUniversal w η ↔ (colourPullback b).IsUniversalArrowTo
          ((colourPullback a).map θ ≫ eqToHom (colourPullback_obj_eq w R)) := by
  have : (toSheafColours X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let i := (toSheafColours X).objObjPreimageIso A
  let j := (toSheafColours Y).objObjPreimageIso R
  let ν := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)
  obtain ⟨η, hη⟩ := (toSheafColours X).map_surjective
    (i.hom ≫ θ ≫ (colourPullback f).map j.inv ≫ ν.hom.app _)
  have hη' : (toSheafColours X).map η ≫ ν.inv.app _ =
      (i.hom ≫ θ) ≫ (colourPullback f).map j.inv :=
    (congrArg (· ≫ ν.inv.app _) hη).trans ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg ((colourPullback f).map j.inv ≫ ·) (Iso.hom_inv_id_app ν _)))))).trans
          ((congrArg (fun m => i.hom ≫ θ ≫ m) (Category.comp_id _)).trans
            (Category.assoc _ _ _).symm)))
  refine ⟨_, _, η, (isUniversalArrowTo_colourPullback_iff f η).symm.trans
    ((iff_of_eq (congrArg (Functor.IsUniversalArrowTo (colourPullback f)) hη')).trans
      ((Functor.IsUniversalArrowTo.postcomp_iff j.inv _).trans
        (Functor.IsUniversalArrowTo.precomp_iff i.hom _))), fun {X' Y' a b g} w => ?_⟩
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have hn := e.hom.naturality j.inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  have key : (colourPullback a).map ((toSheafColours X).map η ≫ ν.inv.app _) ≫
        eqToHom (colourPullback_obj_eq w ((toSheafColours Y).obj _)) =
      (colourPullback a).map i.hom ≫ ((colourPullback a).map θ ≫
        eqToHom (colourPullback_obj_eq w R)) ≫
        (colourPullback b).map ((colourPullback g).map j.inv) := by
    rw [hη', ← he, ← he]
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg (fun m => (colourPullback a).map i.hom ≫ (colourPullback a).map θ ≫ m) hn
  refine (isUniversalArrowTo_colourPullback_iff b _).symm.trans ?_
  refine (iff_of_eq (congrArg (Functor.IsUniversalArrowTo (colourPullback b))
    ((colourPullback_map_preimage_comp w η).trans key))).trans ?_
  exact (Functor.IsUniversalArrowTo.precomp_iff ((colourPullback a).map i.hom) _).trans
    (Functor.IsUniversalArrowTo.postcomp_iff ((colourPullback g).map j.inv) _)

end SatakeTheory
