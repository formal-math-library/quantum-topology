import Canon.Other.Proofs.Lemmas.Category.Action.Descent
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Family

/-!
# Actions of a Deligne–Kelly product

Let `box : C × D ⥤ P` be a monoidal functor which is a Deligne–Kelly product. An action of pairs on
a locally presentable linear category which is linear and cocontinuous in each of the three
variables is the restriction of an action of `P`, linear and cocontinuous in each variable.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u₁ u₂ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{v} M]
  [MonoidalLeftAction (C × D) M] {box : C × D ⥤ P} [box.Monoidal]

/-- An action of pairs extends to the Deligne–Kelly product, compatibly. -/
theorem IsDeligneKellyProduct.exists_action (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (hPl : ∀ A : P, IsCocontinuousLinear k (tensorLeft A))
    (hPr : ∀ A : P, IsCocontinuousLinear k (tensorRight A))
    (hl : ∀ x : C × D, IsCocontinuousLinear k (actionLeft M x))
    (hr : ∀ m : M, IsCocontinuousBilinear k
      (Functor.curry.obj ((curriedAction (C × D) M).flip.obj m))) :
    ∃ _ : MonoidalLeftAction P M,
      (∀ p : P, IsCocontinuousLinear k (actionLeft M p)) ∧
      (∀ m : M, IsCocontinuousLinear k (actionRight P m)) ∧
      ∃ θ : ∀ (x : C × D) (m : M), x ⊙ₗ m ≅ box.obj x ⊙ₗ m,
        (∀ {x y : C × D} (f : x ⟶ y) (m : M),
          f ⊵ₗ m ≫ (θ y m).hom = (θ x m).hom ≫ box.map f ⊵ₗ m) ∧
        (∀ (x : C × D) {m n : M} (g : m ⟶ n),
          x ⊴ₗ g ≫ (θ x n).hom = (θ x m).hom ≫ box.obj x ⊴ₗ g) ∧
        (∀ (x y : C × D) (m : M),
          (θ (x ⊗ y) m).hom ≫ δ box x y ⊵ₗ m ≫ (αₗ (box.obj x) (box.obj y) m).hom =
            (αₗ x y m).hom ≫ (θ x (y ⊙ₗ m)).hom ≫ box.obj x ⊴ₗ (θ y m).hom) ∧
        ∀ m : M, (θ (𝟙_ (C × D)) m).hom ≫ η box ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom := by
  obtain ⟨T, hT, ⟨eT⟩⟩ := h.exists_family (curriedAction (C × D) M).flip hr
  have hT' : ∀ p, IsCocontinuousLinear k (T.flip.obj p) :=
    h.isCocontinuousLinear_flip hT fun x ↦ (hl x).of_iso
      (NatIso.ofComponents (fun m ↦ ((eT.app m).app x).symm)
        fun g ↦ congr_app (eT.inv.naturality g) x)
  exact exists_action_of_restriction (b := box) (S := IsCocontinuousLinear k)
    (S' := IsCocontinuousLinear k) (fun hF hG θ ↦ h.exists_natTrans_pairs hF hG θ)
    (fun hF hG _ _ e ↦ h.natTrans_ext_pairs hF hG e)
    (fun A _ hF ↦ ⟨(hPl A).comp hF, (hPr A).comp hF⟩)
    (fun hF hG ↦ hF.comp hG) (fun hF hG ↦ hF.comp hG)
    T.flip hT' hT (fun x m ↦ (eT.app m).app x)
    (fun f m ↦ (eT.hom.app m).naturality f)
    (fun x _ _ g ↦ congr_app (eT.hom.naturality g) x)

end Canon
