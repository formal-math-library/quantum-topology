import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionPrimes
import Canon.Lemmas.MainEquivalence.ProjectiveLine.PuncturedLine

/-!
# Covectors of a complement along the projective line

Let a functor be like inverse image to the product with a projective line: full to both charts, and
on their intersection like inverse image to a punctured line. Then the maps from the image of a free
generator to a complement of the image of an object have the characteristic variety of this object,
two degrees lower.

## Main result

* `CategoryTheory.primes_eq_of_isComplement`: the characteristic variety.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Category Limits Pretriangulated

/-- A map that is compatible with endomorphisms is so after translation. -/
theorem Functor.shift_comp_eq {S C : Type*} [Category* S] [Category* C] [HasShift S ℤ]
    [HasShift C ℤ] {F : S ⥤ C} [F.CommShift ℤ] {G : C} {N : S} {c : G ⟶ F.obj N} {a : G ⟶ G}
    {b : N ⟶ N} (h : a ≫ c = c ≫ F.map b) (n : ℤ) :
    a⟦n⟧' ≫ c⟦n⟧' ≫ (F.commShiftIso n).inv.app N =
      (c⟦n⟧' ≫ (F.commShiftIso n).inv.app N) ≫ F.map (b⟦n⟧' ) := by
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, F.commShiftIso_inv_naturality, assoc]

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃ w w'

variable {k A D E : Type*} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D] [Ring E]
  [Algebra k E] {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : Triangulated.GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [R₀.IsLeftAdjoint] [R₁.IsLeftAdjoint] [Linear k C] [Linear k C₀]
  [Linear k C₀₁] [R₀.Linear k] [S₀.Linear k] [∀ n : ℤ, (shiftFunctor C n).Linear k] {S : Type*}
  [Category* S] [Preadditive S] [HasShift S ℤ] [Linear k S] [∀ n : ℤ, (shiftFunctor S n).Additive]
  [∀ n : ℤ, (shiftFunctor S n).Linear k] {F : S ⥤ C} [F.Additive] [F.Linear k] [F.CommShift ℤ]
  {H : S ⥤ ModuleCat.{w} D} [H.Additive] [H.Linear k] {H' : C₀₁ ⥤ ModuleCat.{w'} E} [H'.Additive]
  [H'.Linear k] {V : S} {e : H.obj V} {V' : C₀₁} {e' : H'.obj V'}

include P in
/-- **The maps to a complement of a pulled back object.** -/
theorem primes_eq_of_isComplement (h : IsFreeGenerator H e) (h' : IsFreeGenerator H' e')
    (u : ∀ M : S, H.obj M →+ H'.obj (S₀.obj (R₀.obj (F.obj M))))
    (hu : ∀ {M M' : S} (f : M ⟶ M') m,
      (H'.map (S₀.map (R₀.map (F.map f)))).hom (u M m) = u M' ((H.map f).hom m))
    {φ : D →ₐ[k] E} {d s : E} {δ : S₀.obj (R₀.obj (F.obj V)) ⟶ V'⟦(1 : ℤ)⟧}
    (T : IsDerivationTriangle φ (h'.action (k := k)) ((F ⋙ R₀ ⋙ S₀).mapRight (h.action (k := k))) d
      (h'.lift (u V e)) δ) (hs : ∀ P, φ P * s = s * φ P)
    (hd : ∀ M, IsPuncturedPullback d s (u M))
    (h₀ : ∀ N, Function.Surjective fun y : V ⟶ N => R₀.map (F.map y))
    (h₁ : ∀ N, Function.Surjective fun y : V ⟶ N => R₁.map (F.map y))
    {N : S} {G : C} {c : G ⟶ F.obj N} (hc : F.IsComplement c)
    {α : A →ₐ[k] End G} {β : A →ₐ[k] End N} (hα : ∀ a, α a ≫ c = c ≫ F.map (β a)) {B : Type*}
    [CommRing B] [IsNoetherianRing B] {n : ℕ} (Φ : DifferentialFrame B (A ⊗[k] D) n) :
    ActionHom.primes Φ (h.action (k := k)) β = ActionHom.primes Φ (F.mapRight (h.action (k := k)))
      (translateAction (translateAction α 1) 1) := by
  have h0 {M : S} (y : V ⟶ M) (hy : S₀.map (R₀.map (F.map y)) = 0) : y = 0 := by
    have h1 := hu y e
    rw [hy, H'.map_zero] at h1
    exact h.hom_ext (((hd _).eq_zero_of_apply_eq_zero h1.symm).trans (by rw [H.map_zero]; rfl))
  obtain ⟨i, hi⟩ := h.exists_bijective_coprod (Q := F ⋙ R₀ ⋙ S₀) h' u hu T hs hd β
  obtain ⟨e⟩ := P.nonempty_actionHom_equiv (β' := translateAction β 1)
    (α := translateAction (translateAction α 1) 1) ((hc.shift 1).shift 1)
    (fun a => Functor.shift_comp_eq (F := F) (N := N⟦(1 : ℤ)⟧) (Functor.shift_comp_eq (hα a) 1) 1)
    h₀ h₁ h0 i hi
  exact e.characteristicPrimes_eq

end CategoryTheory

end
