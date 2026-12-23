/-
Condensates of sums of objects are the 2-retracts of their direct sums.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.Bicategory.DirectSum.Components

/-!
# Condensates of sums and 2-retracts of direct sums

* `Supplements.isCondensate_iff_exists_directSum`: in a linear 2-category with finite direct sums
  an object is a condensate of sums of a family exactly when it is a 2-retract of the direct sum of
  finitely many of its objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits

namespace Supplements

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {α : Type*} {p : α → B} {y : B}

/-- A 2-retract of the direct sum of finitely many objects of a family is a condensate of sums of
the family. -/
theorem isCondensate_of_directSum [IsLocallyAdditive B.Obj] {n : ℕ} {a : Fin n → α}
    (S : FamilyDirectSum fun t => (p (a t) : B.Obj)) {f : (y : B.Obj) ⟶ S.pt} {g : S.pt ⟶ y}
    {s : 𝟙 (y : B.Obj) ⟶ f ≫ g} {r : f ≫ g ⟶ 𝟙 (y : B.Obj)} (h : s ≫ r = 𝟙 (𝟙 (y : B.Obj))) :
    B.IsCondensate p y := by
  let e (t : Fin n) : f ≫ (S.π t ≫ S.incl t) ≫ g ≅ (f ≫ S.π t) ≫ S.incl t ≫ g :=
    whiskerLeftIso f (α_ _ _ _) ≪≫ (α_ _ _ _).symm
  refine ⟨n, a, fun t => f ≫ S.π t, fun t => S.incl t ≫ g,
    fun t => s ≫ f ◁ ((λ_ g).inv ≫ S.split t ▷ g) ≫ (e t).hom,
    fun t => (e t).inv ≫ f ◁ (S.merge t ▷ g ≫ (λ_ g).hom) ≫ r, ?_⟩
  have h' (t : Fin n) : (s ≫ f ◁ ((λ_ g).inv ≫ S.split t ▷ g) ≫ (e t).hom) ≫
      (e t).inv ≫ f ◁ (S.merge t ▷ g ≫ (λ_ g).hom) ≫ r =
        s ≫ whiskerLeftHom f g g ((λ_ g).inv ≫
          whiskerRightHom (𝟙 S.pt) (𝟙 S.pt) g (S.split t ≫ S.merge t) ≫ (λ_ g).hom) ≫ r := by
    change _ = s ≫ f ◁ ((λ_ g).inv ≫ (S.split t ≫ S.merge t) ▷ g ≫ (λ_ g).hom) ≫ r
    simp
  rw [Finset.sum_congr rfl fun t _ => h' t, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← map_sum, S.total, ← h]
  change s ≫ f ◁ ((λ_ g).inv ≫ 𝟙 (𝟙 S.pt) ▷ g ≫ (λ_ g).hom) ≫ r = _
  simp

/-- **Condensates of sums are the 2-retracts of direct sums.**  In a linear 2-category with finite
direct sums an object is a condensate of sums of a family exactly when it is a 2-retract of the
direct sum of finitely many of its objects. -/
theorem isCondensate_iff_exists_directSum [HasFiniteDirectSums B.Obj] :
    B.IsCondensate p y ↔ ∃ (n : ℕ) (a : Fin n → α) (S : FamilyDirectSum fun t => (p (a t) : B.Obj))
      (f : (y : B.Obj) ⟶ S.pt) (g : S.pt ⟶ y) (s : 𝟙 (y : B.Obj) ⟶ f ≫ g)
      (r : f ≫ g ⟶ 𝟙 (y : B.Obj)), s ≫ r = 𝟙 (𝟙 (y : B.Obj)) := by
  constructor
  · rintro ⟨n, a, f, g, s, r, h⟩
    obtain ⟨S⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums B.Obj (Fin n) fun t => p (a t)
    obtain ⟨l, m, ⟨i⟩⟩ := S.exists_retract_id (a := id) h
    exact ⟨n, a, S, l, m, i.i, i.r, i.retract⟩
  · rintro ⟨n, a, S, f, g, s, r, h⟩
    exact isCondensate_of_directSum S h

end Supplements
