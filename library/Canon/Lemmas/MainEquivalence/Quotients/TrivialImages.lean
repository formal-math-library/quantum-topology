import Canon.Lemmas.MainEquivalence.DegreeParts.FixedArrows
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Objects with trivial images

Let a finite group act on a monoidal category and fix a monoidal functor `P` to it.  Suppose that
the maps between values of `P` that the group fixes are the values of maps.  If the value of `E` is
trivial, then `E` has finite order: the group changes a trivialisation by a cocycle, and the power
of the cocycle by the order of the group is a coboundary.

## Main definitions

* `MainEquivalence.moveMap`: images of maps between values of a functor that is fixed.
* `MainEquivalence.tensorImages`: products of maps between values.

## Main results

* `MainEquivalence.existsUnique_map_of_moveMap`: maps that the group fixes.
* `MainEquivalence.toSkeleton_pow_card_eq_one`: the order of `E`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D}

section Fixed

variable {Q : D ⥤ D} (h : P ⋙ Q = P) {X Y Z : C}

/-- The image of a map between values of `P` under a functor that fixes `P`. -/
def moveMap (f : P.obj X ⟶ P.obj Y) : P.obj X ⟶ P.obj Y :=
  eqToHom (Functor.congr_obj h X).symm ≫ Q.map f ≫ eqToHom (Functor.congr_obj h Y)

/-- Images of composites. -/
theorem moveMap_comp (f : P.obj X ⟶ P.obj Y) (g : P.obj Y ⟶ P.obj Z) :
    moveMap h (f ≫ g) = moveMap h f ≫ moveMap h g := by
  simp [moveMap]

/-- Values of maps are fixed. -/
theorem moveMap_map (f : X ⟶ Y) : moveMap h (P.map f) = P.map f := by
  have := Functor.congr_hom h f
  simp only [Functor.comp_map] at this
  simp [moveMap, this]

/-- Images under composites of functors. -/
theorem moveMap_moveMap {Q' Q'' : D ⥤ D} (h' : P ⋙ Q' = P) (h'' : P ⋙ Q'' = P)
    (e : Q' ⋙ Q = Q'') (f : P.obj X ⟶ P.obj Y) : moveMap h (moveMap h' f) = moveMap h'' f := by
  subst e
  simp [moveMap, eqToHom_map]

end Fixed

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [P.Monoidal]

variable (P) in
/-- The product of maps between values. -/
def tensorImages {X X' Y Y' : C} (f : P.obj X ⟶ P.obj Y) (g : P.obj X' ⟶ P.obj Y') :
    P.obj (X ⊗ X') ⟶ P.obj (Y ⊗ Y') :=
  δ P X X' ≫ (f ⊗ₘ g) ≫ μ P Y Y'

/-- Products of composites. -/
theorem tensorImages_comp {X X' Y Y' Z Z' : C} (f : P.obj X ⟶ P.obj Y) (g : P.obj X' ⟶ P.obj Y')
    (f' : P.obj Y ⟶ P.obj Z) (g' : P.obj Y' ⟶ P.obj Z') :
    tensorImages P (f ≫ f') (g ≫ g') = tensorImages P f g ≫ tensorImages P f' g' := by
  simp only [tensorImages, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc]

/-- Products of endomorphisms of the unit are composites, in both orders. -/
theorem map_inv_comp_tensorImages (a b : P.obj (𝟙_ C) ⟶ P.obj (𝟙_ C)) :
    P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P a b = a ≫ b ≫ P.map (λ_ (𝟙_ C)).inv ∧
      P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P a b = b ≫ a ≫ P.map (λ_ (𝟙_ C)).inv := by
  have h₁ (a : P.obj (𝟙_ C) ⟶ P.obj (𝟙_ C)) :
      P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P a (𝟙 _) = a ≫ P.map (λ_ (𝟙_ C)).inv := by
    rw [unitors_inv_equal, Functor.Monoidal.map_rightUnitor_inv]
    simp only [tensorImages, Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_id,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  have h₂ (a : P.obj (𝟙_ C) ⟶ P.obj (𝟙_ C)) :
      P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P (𝟙 _) a = a ≫ P.map (λ_ (𝟙_ C)).inv := by
    rw [Functor.Monoidal.map_leftUnitor_inv]
    simp only [tensorImages, Category.assoc, Functor.Monoidal.μ_δ_assoc, id_tensorHom,
      ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  have h := tensorImages_comp a (𝟙 _) (𝟙 _) b
  have h' := tensorImages_comp (𝟙 _) b a (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at h h'
  exact ⟨by rw [h, reassoc_of% h₁, h₂], by rw [h', reassoc_of% h₂, h₁]⟩

/-- Images of products under a monoidal functor that fixes `P`. -/
theorem moveMap_tensorImages {Q : D ⥤ D} [Q.Monoidal] (h : P ⋙ Q = P)
    (hμ : ∀ X Y, μ Q (P.obj X) (P.obj Y) ≫ Q.map (μ P X Y) ≫ eqToHom (Functor.congr_obj h (X ⊗ Y)) =
      (eqToHom (Functor.congr_obj h X) ⊗ₘ eqToHom (Functor.congr_obj h Y)) ≫ μ P X Y)
    {X X' Y Y' : C} (f : P.obj X ⟶ P.obj Y) (g : P.obj X' ⟶ P.obj Y') :
    moveMap h (tensorImages P f g) = tensorImages P (moveMap h f) (moveMap h g) := by
  have h₁ : μ P X X' ≫ eqToHom (Functor.congr_obj h (X ⊗ X')).symm =
      (eqToHom (Functor.congr_obj h X).symm ⊗ₘ eqToHom (Functor.congr_obj h X').symm) ≫
        μ Q (P.obj X) (P.obj X') ≫ Q.map (μ P X X') := by
    rw [← cancel_mono (eqToHom (Functor.congr_obj h (X ⊗ X')))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hμ X X',
      tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp]
  have h₂ : Q.map (μ P X X') ≫ Q.map (δ P X X') = 𝟙 _ := by
    rw [← Q.map_comp, Functor.Monoidal.μ_δ, Q.map_id]
  have h₃ := μ_natural Q f g
  rw [← cancel_epi (μ P X X')]
  simp only [moveMap, tensorImages, Functor.map_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃, hμ]
  simp only [tensorHom_comp_tensorHom_assoc]

end Monoidal

variable {G : Type*} [Group G] {Q : G → D ⥤ D} (hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ))
  (hP : ∀ σ, P ⋙ Q σ = P)

include hQ

/-- **Maps that the group fixes** are values of maps if they are so on an equivalent category. -/
theorem existsUnique_map_of_moveMap {A : Type*} [Category* A] (θ : A ⥤ C) [θ.IsEquivalence]
    (hR : ∀ σ, (θ ⋙ P) ⋙ Q σ = θ ⋙ P)
    (H : ∀ {M : ActedObject Q hQ} {N N' : A} {e : M.obj ⟶ (θ ⋙ P).obj N} [IsIso e],
      (M.onArrows hR).IsInvariant e → ∀ {φ : M.obj ⟶ (θ ⋙ P).obj N'},
        (M.onArrows hR).IsInvariant φ → ∃! ψ : N ⟶ N', e ≫ (θ ⋙ P).map ψ = φ)
    {X Y : C} {f : P.obj X ⟶ P.obj Y} (hf : ∀ σ, moveMap (hP σ) f = f) : ∃! g, P.map g = f := by
  let i := θ.objObjPreimageIso X
  let j := θ.objObjPreimageIso Y
  let M : ActedObject Q hQ := ActedObject.ofFixed hP X
  have hi : (M.onArrows hR).IsInvariant (X := θ.objPreimage X) (P.map i.inv) := fun σ =>
    moveMap_map (hP σ) i.inv
  have hj : (M.onArrows hR).IsInvariant (X := θ.objPreimage Y) (f ≫ P.map j.inv) := fun σ =>
    (moveMap_comp (hP σ) f (P.map j.inv)).trans
      (congrArg₂ (· ≫ ·) (hf σ) (moveMap_map (hP σ) j.inv))
  let e : M.obj ⟶ (θ ⋙ P).obj (θ.objPreimage X) := P.map i.inv
  have : IsIso e := inferInstanceAs (IsIso (P.map i.inv))
  obtain ⟨ψ, hψ, hψ'⟩ := H (e := e) hi hj
  have h₁ : P.map i.inv ≫ P.map (θ.map ψ) = f ≫ P.map j.inv := hψ
  refine ⟨i.inv ≫ θ.map ψ ≫ j.hom, ?_, fun g hg => ?_⟩
  · simp only [Functor.map_comp]
    rw [reassoc_of% h₁, ← P.map_comp, j.inv_hom_id, P.map_id, Category.comp_id]
  · have h₂ := hψ' (θ.preimage (i.hom ≫ g ≫ j.inv)) (by
      change P.map i.inv ≫ P.map (θ.map (θ.preimage (i.hom ≫ g ≫ j.inv))) = f ≫ P.map j.inv
      rw [θ.map_preimage, ← P.map_comp, i.inv_hom_id_assoc, P.map_comp, hg])
    rw [← h₂, θ.map_preimage]
    simp

variable [MonoidalCategory C] [MonoidalCategory D] [P.Monoidal] [∀ σ, (Q σ).Monoidal] [Finite G]

/-- **An object whose value is trivial has finite order**, if the maps that the group fixes are
values of maps. -/
theorem toSkeleton_pow_card_eq_one
    (hμ : ∀ σ X Y, μ (Q σ) (P.obj X) (P.obj Y) ≫ (Q σ).map (μ P X Y) ≫
      eqToHom (Functor.congr_obj (hP σ) (X ⊗ Y)) = (eqToHom (Functor.congr_obj (hP σ) X) ⊗ₘ
        eqToHom (Functor.congr_obj (hP σ) Y)) ≫ μ P X Y)
    (H : ∀ {X Y : C} {f : P.obj X ⟶ P.obj Y}, (∀ σ, moveMap (hP σ) f = f) → ∃! g, P.map g = f)
    {E : C} (x : P.obj (𝟙_ C) ≅ P.obj E) : toSkeleton E ^ Nat.card G = 1 := by
  have := Fintype.ofFinite G
  let _ : CommMonoid (End (P.obj (𝟙_ C))) :=
    { mul_comm := fun a b => by
        obtain ⟨h₁, h₂⟩ := map_inv_comp_tensorImages a b
        rw [h₁, ← Category.assoc, ← Category.assoc, cancel_mono] at h₂
        exact h₂.symm }
  have hid (σ) (X : C) : moveMap (hP σ) (𝟙 (P.obj X)) = 𝟙 _ := by rw [← P.map_id, moveMap_map]
  let t (σ : G) : End (P.obj (𝟙_ C)) →* End (P.obj (𝟙_ C)) :=
    { toFun := fun a => moveMap (hP σ) a
      map_one' := hid σ _
      map_mul' := fun a b => moveMap_comp (hP σ) b a }
  let c (σ : G) : End (P.obj (𝟙_ C)) := moveMap (hP σ) x.hom ≫ x.inv
  have hc (σ) : moveMap (hP σ) x.hom = c σ ≫ x.hom := by simp [c]
  have hc' (σ τ) : c (σ * τ) = t σ (c τ) * c σ := by
    have h : moveMap (hP σ) (moveMap (hP τ) x.hom) = moveMap (hP σ) (c τ) ≫ c σ ≫ x.hom := by
      rw [hc τ, moveMap_comp, hc σ]
    rw [mul_comm]
    change moveMap (hP (σ * τ)) x.hom ≫ x.inv = moveMap (hP σ) (c τ) ≫ c σ
    rw [← moveMap_moveMap (hP σ) (hP τ) _ (hQ σ τ), h, Category.assoc, Category.assoc,
      x.hom_inv_id, Category.comp_id]
  have h (n : ℕ) : ∃ (F : C) (y : P.obj (𝟙_ C) ≅ P.obj F), toSkeleton F = toSkeleton E ^ n ∧
      ∀ σ, moveMap (hP σ) y.hom = (c σ ^ n : End _) ≫ y.hom := by
    induction n with
    | zero => exact ⟨𝟙_ C, Iso.refl _, rfl, fun σ => by simpa using hid σ _⟩
    | succ n ih =>
      obtain ⟨F, y, hF, hy⟩ := ih
      refine ⟨F ⊗ E, P.mapIso (λ_ (𝟙_ C)).symm ≪≫ (Functor.Monoidal.μIso P _ _).symm ≪≫
        (y ⊗ᵢ x) ≪≫ Functor.Monoidal.μIso P F E, ?_, fun σ => ?_⟩
      · rw [Skeleton.toSkeleton_tensorObj, hF, pow_succ]
      · change moveMap (hP σ) (P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P y.hom x.hom) =
          _ ≫ P.map (λ_ (𝟙_ C)).inv ≫ tensorImages P y.hom x.hom
        rw [moveMap_comp, moveMap_map, moveMap_tensorImages _ (hμ σ), hy, hc, tensorImages_comp,
          ← Category.assoc, (map_inv_comp_tensorImages _ _).1, pow_succ']
        simp only [Category.assoc]
        exact (Category.assoc _ _ _).symm
  obtain ⟨F, y, hF, hy⟩ := h (Nat.card G)
  let b : End (P.obj (𝟙_ C)) := ∏ σ, c σ
  have hb (σ) : t σ b * c σ ^ Nat.card G = b := by
    rw [map_prod, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    simp only [← hc']
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl
  have ht (σ) {X Y : C} (f : P.obj X ≅ P.obj Y) :
      moveMap (hP σ) f.hom ≫ moveMap (hP σ) f.inv = 𝟙 _ := by
    rw [← moveMap_comp, f.hom_inv_id, hid]
  have : IsIso b := by
    refine (isUnit_iff_isIso b).1 (Finset.prod_induction c IsUnit (fun _ _ => IsUnit.mul)
      isUnit_one fun σ _ => (isUnit_iff_isIso (c σ)).2 ?_)
    have : IsIso (moveMap (hP σ) x.hom) := ⟨_, ht σ x, ht σ x.symm⟩
    exact IsIso.comp_isIso
  let f : P.obj (𝟙_ C) ≅ P.obj F := asIso b ≪≫ y
  have hf (σ) : moveMap (hP σ) f.hom = f.hom := by
    change moveMap (hP σ) (b ≫ y.hom) = b ≫ y.hom
    nth_rw 2 [← hb σ]
    rw [moveMap_comp, hy, mul_comm]
    exact (Category.assoc _ _ _).symm
  have hf' (σ) : moveMap (hP σ) f.inv = f.inv := by
    rw [← cancel_epi f.hom, f.hom_inv_id, ← ht σ f, hf]
  obtain ⟨g, hg, -⟩ := H hf
  obtain ⟨g', hg', -⟩ := H hf'
  have h₁ {X : C} {l : X ⟶ X} (hl : P.map l = 𝟙 _) : l = 𝟙 X :=
    (H fun σ => hid σ X).unique hl (P.map_id X)
  rw [← hF]
  exact toSkeleton_eq_toSkeleton_iff.2
    ⟨⟨g', g, h₁ (by simp [hg, hg']), h₁ (by simp [hg, hg'])⟩⟩

end MainEquivalence
