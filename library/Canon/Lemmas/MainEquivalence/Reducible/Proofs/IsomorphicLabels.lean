import Canon.Lemmas.MainEquivalence.Reducible.ImageValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TelescopeImages

/-!
# Telescopes for isomorphic labels

A telescope of products of labels with powers of an object is one for isomorphic labels, with the
same values.

## Main result

* `SatakeTheory.MainEquivalence.LabelTelescope.exists_of_iso`
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ₀ Ψ : 𝒟 ⥤ 𝒞} [Ψ₀.Monoidal] [Ψ.Monoidal] {J : 𝒟}
  {C A : 𝒞} {ι₀ : Ψ₀.obj J ⟶ C} {ι : Ψ.obj J ⟶ C} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯]
  [HasZeroObject 𝒯] [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
  [HasCoproducts.{w} 𝒯] {Q : 𝒞 ⥤ 𝒯} (T₀ : LabelTelescope.{w} ι₀ Q (Q.obj A)) (θ : Ψ₀ ≅ Ψ)
  [NatTrans.IsMonoidal θ.hom]

/-- **Telescopes for isomorphic labels**, with their values. -/
theorem LabelTelescope.exists_of_iso [IsIdempotentComplete 𝒯] [HasColimitsOfShape (Discrete ℕ) 𝒯]
    (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X)) (hj : θ.hom.app J ≫ ι = ι₀) {𝒲 : Type*}
    [Category* 𝒲] [MonoidalCategory 𝒲] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {β : F.obj A ⟶ 𝟙_ 𝒲} {l : 𝒟}
    {φ₀ : (Ψ₀ ⋙ F).obj l ⟶ 𝟙_ 𝒲} {γ : F.obj C ⟶ 𝟙_ 𝒲} (h : T₀.HasValues F β φ₀ γ)
    {φ : (Ψ ⋙ F).obj l ⟶ 𝟙_ 𝒲} (hφ : F.map (θ.hom.app l) ≫ φ = φ₀) :
    ∃ T : LabelTelescope.{w} ι Q (Q.obj A), T.HasValues F β φ γ := by
  let q : Q ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Q := Functor.rightUnitor Q ≪≫ (Functor.leftUnitor Q).symm
  let θ' : Ψ₀ ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Ψ := Functor.rightUnitor _ ≪≫ θ ≪≫ (Functor.leftUnitor _).symm
  let Θ : F ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ F := Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm
  have : NatTrans.IsMonoidal θ'.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.rightUnitor _).hom ≫ θ.hom ≫ (Functor.leftUnitor _).inv))
  have : NatTrans.IsMonoidal Θ.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv))
  obtain ⟨T, hT⟩ := T₀.exists_hasImage (B := 𝟭 _) (P := 𝟭 _) q (Λ := 𝟭 _) (θ := θ')
    (j := Iso.refl J) (c := Iso.refl C) (ι := ι) (Iso.refl A) h𝒯 (by simpa [θ'] using hj)
  refine ⟨T, h.of_hasImage hT (K := 𝟭 _) (Θ := Θ) ?_ ?_ ?_⟩
  · simp [Θ]
  · simpa [Θ, θ'] using hφ
  · simp [Θ]

end SatakeTheory.MainEquivalence

end
