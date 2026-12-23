import Canon.Lemmas.MainEquivalence.DirectImage.Complement
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionHom
import Canon.Lemmas.MainEquivalence.ProjectiveLine.MayerVietoris

/-!
# The complement of a pulled back object on two charts

Let a triangulated category be glued from two parts, and let a functor to it be full on both of
them, as pullback along a projective line is. If the maps between pulled back objects on the
intersection are the sum of those that are pulled back and of a module, then this module is that of
the maps to a complement of the functor.

## Main definition

* `CategoryTheory.ActionHom.map`: a functor on maps.

## Main results

* `CategoryTheory.Triangulated.GluedPair.exists_connecting_of_surjective`: the connecting maps.
* `CategoryTheory.Triangulated.GluedPair.nonempty_actionHom_equiv`: the complement.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Category Limits Pretriangulated

variable {k A D : Type*} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]

/-- A functor on maps between objects on which algebras act. -/
def ActionHom.map {C C' : Type*} [Category* C] [Preadditive C] [Linear k C] [Category* C']
    [Preadditive C'] [Linear k C'] (F : C ⥤ C') [F.Additive] [F.Linear k] {X G : C}
    (ρ : D →ₐ[k] (End X)ᵐᵒᵖ) (α : A →ₐ[k] End G) :
    ActionHom ρ α →ₗ[A ⊗[k] D] ActionHom (F.mapRight ρ) ((F.mapEndAlgHom G).comp α) :=
  linearMap F.mapAddHom (fun _ _ => F.map_comp _ _) fun _ _ => F.map_comp _ _

namespace Triangulated.GluedPair

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [R₀.IsTriangulated] [R₁.IsTriangulated] [R₀.IsLeftAdjoint]
  [R₁.IsLeftAdjoint] {S : Type*} [Category* S] [Preadditive S] [HasShift S ℤ] {F : S ⥤ C}
  [F.Additive] [F.CommShift ℤ] {V : S}

include P

/-- **The connecting maps between pulled back objects.** -/
theorem exists_connecting_of_surjective
    (h₀ : ∀ N, Function.Surjective fun y : V ⟶ N => R₀.map (F.map y))
    (h₁ : ∀ N, Function.Surjective fun y : V ⟶ N => R₁.map (F.map y)) (N : S) :
    ∃ g : (S₀.obj (R₀.obj (F.obj V)) ⟶ S₀.obj (R₀.obj (F.obj N))) →+
        (F.obj V ⟶ F.obj (N⟦(1 : ℤ)⟧)),
      (∀ (w : V ⟶ V) f, g (S₀.map (R₀.map (F.map w)) ≫ f) = F.map w ≫ g f) ∧
      (∀ f (b : N ⟶ N), g (f ≫ S₀.map (R₀.map (F.map b))) = g f ≫ F.map (b⟦(1 : ℤ)⟧' )) ∧
      (∀ f, g f = 0 ↔ ∃ y, S₀.map (R₀.map (F.map y)) = f) ∧
      ∀ f, R₀.map f = 0 ∧ R₁.map f = 0 ↔ ∃ x, g x = f := by
  obtain ⟨κ, hκ, hκ', hκe⟩ := P.exists_connecting
  let θ := (F.commShiftIso (1 : ℤ)).app N
  have hP {M : S} (y : M ⟶ N) : S₀.map (R₀.map (F.map y)) ≫ (P.iso _).hom =
      (P.iso _).hom ≫ S₁.map (R₁.map (F.map y)) := P.natural (F.map y)
  refine ⟨(Preadditive.rightComp (F.obj V) θ.inv).comp
    ((κ (F.obj V) (F.obj N)).comp (Preadditive.rightComp _ (P.iso (F.obj N)).hom)),
    fun w f => ?_, fun f b => ?_, fun f => ?_, fun f => ?_⟩
  · change κ _ _ ((_ ≫ f) ≫ _) ≫ _ = F.map w ≫ _ ≫ _
    rw [assoc, hκ, assoc]
    rfl
  · change κ _ _ ((f ≫ _) ≫ _) ≫ _ = (κ _ _ (f ≫ _) ≫ _) ≫ _
    rw [assoc, hP, ← assoc, hκ', assoc, assoc]
    exact congrArg (_ ≫ ·) (F.commShiftIso_inv_naturality b 1)
  · change κ _ _ (f ≫ (P.iso _).hom) ≫ θ.inv = 0 ↔ _
    rw [Preadditive.IsIso.comp_right_eq_zero, (hκe _ _).1]
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨y, rfl⟩ := h₀ _ a
      obtain ⟨y', rfl⟩ := h₁ _ b
      refine ⟨y - y', (cancel_mono (P.iso _).hom).1 (Eq.trans ?_ hab)⟩
      rw [difference_apply, ← hP, ← Preadditive.sub_comp, ← S₀.map_sub, ← R₀.map_sub, ← F.map_sub]
    · rintro ⟨y, rfl⟩
      exact ⟨(R₀.map (F.map y), 0), by rw [difference_apply, S₁.map_zero, comp_zero, sub_zero]⟩
  · have h := (hκe (F.obj V) (F.obj N)).2 (f ≫ θ.hom)
    rw [Prod.ext_iff] at h
    simp only [Functor.map_comp, Prod.fst_zero, Prod.snd_zero,
      Preadditive.IsIso.comp_right_eq_zero] at h
    rw [h]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ (P.iso _).inv, ?_⟩
      change κ _ _ ((x ≫ _) ≫ (P.iso _).hom) ≫ θ.inv = f
      rw [assoc, Iso.inv_hom_id, comp_id, hx, assoc, Iso.hom_inv_id, comp_id]
    · rintro ⟨x, rfl⟩
      refine ⟨x ≫ (P.iso _).hom, ?_⟩
      change _ = (κ _ _ (x ≫ _) ≫ θ.inv) ≫ θ.hom
      rw [assoc, Iso.inv_hom_id, comp_id]

variable [Linear k C] [Linear k C₀] [Linear k C₀₁] [R₀.Linear k] [S₀.Linear k] [Linear k S]
  [F.Linear k] [∀ n : ℤ, (shiftFunctor S n).Additive] [(shiftFunctor S (1 : ℤ)).Linear k]

/-- **The maps to a complement of a pulled back object.** -/
theorem nonempty_actionHom_equiv {N N' : S} {σ : D →ₐ[k] (End V)ᵐᵒᵖ} {β : A →ₐ[k] End N}
    {β' : A →ₐ[k] End N'} {G : C} {α : A →ₐ[k] End G} {c : G ⟶ F.obj (N'⟦(1 : ℤ)⟧)}
    (hc : F.IsComplement c) (hα : ∀ a, α a ≫ c = c ≫ F.map ((β' a)⟦(1 : ℤ)⟧' ))
    (h₀ : ∀ N, Function.Surjective fun y : V ⟶ N => R₀.map (F.map y))
    (h₁ : ∀ N, Function.Surjective fun y : V ⟶ N => R₁.map (F.map y))
    (h : ∀ y : V ⟶ N'⟦(1 : ℤ)⟧, S₀.map (R₀.map (F.map y)) = 0 → y = 0)
    (i : ActionHom σ β →ₗ[A ⊗[k] D] ActionHom ((F ⋙ R₀ ⋙ S₀).mapRight σ)
      (((F ⋙ R₀ ⋙ S₀).mapEndAlgHom _).comp β'))
    (hi : Function.Bijective ((ActionHom.map (F ⋙ R₀ ⋙ S₀) σ β').coprod i)) :
    Nonempty (ActionHom σ β ≃ₗ[A ⊗[k] D] ActionHom (F.mapRight σ) α) := by
  obtain ⟨g₀, hgV, hgN, hg, hg'⟩ := P.exists_connecting_of_surjective h₀ h₁ N'
  let β₁ := ((shiftFunctor S (1 : ℤ)).mapEndAlgHom N').comp β'
  let g : ActionHom ((F ⋙ R₀ ⋙ S₀).mapRight σ) (((F ⋙ R₀ ⋙ S₀).mapEndAlgHom _).comp β')
      →ₗ[A ⊗[k] D] ActionHom (F.mapRight σ) ((F.mapEndAlgHom _).comp β₁) :=
    ActionHom.linearMap g₀ (fun a x => hgN x (β' a)) fun Q x => hgV (σ Q).unop x
  let e : (ActionHom (F.mapRight σ) α × ActionHom σ β₁) ≃ₗ[A ⊗[k] D]
      ActionHom (F.mapRight σ) ((F.mapEndAlgHom _).comp β₁) :=
    LinearEquiv.ofBijective ((ActionHom.linearMap (Preadditive.rightComp (F.obj V) c)
      (fun a (x : F.obj V ⟶ G) => (assoc _ _ _).trans ((congrArg (x ≫ ·) (hα a)).trans
        (assoc _ _ _).symm)) fun _ _ => assoc _ _ _).coprod (ActionHom.map F σ β₁)) (hc V)
  let ζ : ActionHom σ β →ₗ[A ⊗[k] D] ActionHom (F.mapRight σ) α :=
    (LinearMap.fst _ _ _).comp (e.symm.toLinearMap.comp (g.comp i))
  have hζ (x : ActionHom σ β) (z : F.obj V ⟶ G) :
      ζ x = z ↔ ∃ y, g₀ (i x) = z ≫ c + F.map y := by
    refine ⟨?_, fun ⟨y, hy⟩ => congrArg _root_.Prod.fst (e.symm_apply_eq (y := (z, y)) |>.2 hy)⟩
    rintro rfl
    exact ⟨(e.symm (g (i x))).2, (e.apply_symm_apply (g (i x))).symm⟩
  refine ⟨LinearEquiv.ofBijective ζ ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hζ x 0).1 hx
    rw [zero_comp, zero_add] at hy
    obtain rfl : y = 0 := h y (by rw [((hg' (F.map y)).2 ⟨i x, hy⟩).1, S₀.map_zero])
    obtain ⟨y', hy'⟩ := (hg (i x)).1 (hy.trans (F.map_zero _ _))
    have h2 := @hi.1 (y', 0) (0, x) (by
      rw [LinearMap.coprod_apply, LinearMap.coprod_apply, map_zero, map_zero, zero_add, add_zero]
      exact hy')
    exact (congrArg _root_.Prod.snd h2).symm
  · obtain ⟨y, hy⟩ := h₀ _ (R₀.map (z ≫ c))
    obtain ⟨y', hy'⟩ := h₁ _ (R₁.map (z ≫ c))
    obtain rfl : y = y' := sub_eq_zero.1 (h _ ((cancel_mono (P.iso _).hom).1 (by
      have h₁ := P.natural (F.map y')
      have h₂ := P.natural (z ≫ c)
      rw [← hy, ← hy', ← h₁] at h₂
      rw [zero_comp, F.map_sub, R₀.map_sub, S₀.map_sub, Preadditive.sub_comp, h₂, sub_self])))
    obtain ⟨f, hf⟩ := (hg' (z ≫ c - F.map y)).1
      ⟨by rw [R₀.map_sub, ← hy, sub_self], by rw [R₁.map_sub, ← hy', sub_self]⟩
    obtain ⟨⟨y', x⟩, rfl⟩ := hi.2 f
    refine ⟨x, (hζ x z).2 ⟨-y, ?_⟩⟩
    rw [F.map_neg, ← sub_eq_add_neg, ← hf, LinearMap.coprod_apply]
    exact ((g₀.map_add _ _).trans ((congrArg (· + _) ((hg _).2 ⟨y', rfl⟩)).trans (zero_add _))).symm

end Triangulated.GluedPair

end CategoryTheory

end
