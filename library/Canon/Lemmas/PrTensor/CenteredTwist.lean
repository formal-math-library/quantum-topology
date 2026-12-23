/-
Twisting the centered structure of a centered bimodule category by a monoidal automorphism
of the central functor.
-/
import Canon.Lemmas.PrTensor.CentralAut
import Canon.PrTensor.Centered

/-!
# Twisted centered structures

Let `C` and `D` be `A`–`B`-central algebras and `M` a centered `C`–`D`-bimodule category
with centered structure `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. A monoidal natural
automorphism `θ` of the central functor `F_C` gives a second centered structure
`η_{p,m} ∘ (θ_p ⊙ₗ m)` on the same bimodule category. The identity bimodule functor is a
centered functor from `M` to the twisted centered bimodule exactly when `θ_p` acts on every
`m` by the identity.

## Main results

* `PrTensor.CenteredBimod.twist`: the twisted centered bimodule category.
* `PrTensor.CenteredBimod.exists_hom_toHom_eq_id_twist_iff`: when the identity bimodule
  functor is centered from `M` to its twist.
* `PrTensor.CenteredBimod.exists_hom_toHom_eq_id_regular_twist_iff`: on the identity centered
  bimodule category this happens only for the identity automorphism.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredBimod

/-- The centered bimodule category `M` with its centered structure twisted by a monoidal
natural automorphism `θ` of the central functor of `C`: the same bimodule category, with
centered structure `η_{p,m} ∘ (θ_p ⊙ₗ m)`. -/
def twist (M : CenteredBimod C D) (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] :
    CenteredBimod C D where
  toBimodCatB := M.toBimodCatB
  centering p m :=
    { hom := ((θ.hom.app p).f ⊵ₗ m) ≫ (M.centering p m).hom
      inv := (M.centering p m).inv ≫ ((θ.inv.app p).f ⊵ₗ m)
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft,
          ← Center.comp_f, Iso.hom_inv_id_app]
        simp
      inv_hom_id := by
        rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
          ← Center.comp_f, Iso.inv_hom_id_app]
        simp }
  centering_naturality {p p' m m'} f g := by
    dsimp only
    have h := M.centering_naturality f g
    have hθ := congrArg Center.Hom.f (θ.hom.naturality f)
    simp only [Center.comp_f] at hθ
    calc ((C.functor.map f).f ⊙ₗₘ g) ≫ ((θ.hom.app p').f ⊵ₗ m') ≫ (M.centering p' m').hom
        = (((C.functor.map f).f ≫ (θ.hom.app p').f) ⊙ₗₘ g) ≫ (M.centering p' m').hom := by
          rw [← Category.assoc, ← MonoidalLeftAction.actionHom_id,
            ← MonoidalLeftAction.actionHom_comp, Category.comp_id]
      _ = (((θ.hom.app p).f ≫ (C.functor.map f).f) ⊙ₗₘ g) ≫ (M.centering p' m').hom := by
          rw [hθ]
      _ = ((θ.hom.app p).f ⊵ₗ m) ≫ ((C.functor.map f).f ⊙ₗₘ g) ≫ (M.centering p' m').hom := by
          rw [← Category.assoc, ← MonoidalLeftAction.actionHom_id,
            ← MonoidalLeftAction.actionHom_comp, Category.id_comp]
      _ = _ := by rw [h, Category.assoc]
  centering_left p c m := by
    dsimp only
    rw [M.centering_left, MonoidalLeftAction.actionHomLeft_action]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, (θ.hom.app p).comm c,
      MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]
  centering_right p m d := by
    dsimp only
    rw [M.centering_right, ← Category.assoc, PrTensorLemmas.actionHomLeft_middleAssocIso_inv,
      Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc]
  centering_tensor p q m := by
    dsimp only
    have hδ : (θ.hom.app (p ⊗ q)).f ≫ (δ C.functor p q).f =
        (δ C.functor p q).f ≫ ((θ.hom.app p).f ⊗ₘ (θ.hom.app q).f) := by
      have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) p q
      have h' : θ.hom.app (p ⊗ q) ≫ δ C.functor p q =
          δ C.functor p q ≫ (θ.hom.app p ⊗ₘ θ.hom.app q) := by
        rw [← cancel_epi (μ C.functor p q), ← Category.assoc, h]
        simp
      simpa using congrArg Center.Hom.f h'
    rw [M.centering_tensor]
    exact PrTensorLemmas.actionHomLeft_comp_tensor_composite (δ C.functor p q).f
      (θ.hom.app (p ⊗ q)).f (θ.hom.app p).f (θ.hom.app q).f hδ (M.centering q m).hom
      (M.centering p m).hom _

/-- The identity bimodule functor underlies a centered functor from a centered bimodule
category to its twist by `θ` exactly when every `θ_p` acts on every object by the
identity. -/
theorem exists_hom_toHom_eq_id_twist_iff (M : CenteredBimod C D) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ F : M ⟶ M.twist θ, F.toHom = 𝟙 M.toBimodCatB) ↔
      ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
        (θ.hom.app p).f ⊵ₗ m = 𝟙 ((C.functor.obj p).1 ⊙ₗ m) := by
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩ p m
    have h := hT p m
    change (M.centering p m).hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((θ.hom.app p).f ⊵ₗ m) ≫ (M.centering p m).hom at h
    rw [Category.comp_id, Category.id_comp] at h
    exact (cancel_mono (M.centering p m).hom).1 (by rw [← h, Category.id_comp])
  · intro h
    refine ⟨⟨𝟙 M.toBimodCatB, fun p m => ?_⟩, rfl⟩
    change (M.centering p m).hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((θ.hom.app p).f ⊵ₗ m) ≫ (M.centering p m).hom
    rw [h p m]
    simp

/-- On the identity centered bimodule category of a central algebra `C`, the identity
bimodule functor is centered from the half-braidings to their twist by `θ` only when `θ` is
the identity: the twisted centered structure is a different one for every other `θ`. -/
theorem exists_hom_toHom_eq_id_regular_twist_iff (C : CentralAlg A B)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] :
    (∃ F : regular C ⟶ (regular C).twist θ, F.toHom = 𝟙 (regular C).toBimodCatB) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) := by
  rw [exists_hom_toHom_eq_id_twist_iff]
  constructor
  · intro h p
    have h1 : (θ.hom.app p).f ▷ 𝟙_ C.carrier = 𝟙 ((C.functor.obj p).1 ⊗ 𝟙_ C.carrier) :=
      h p (𝟙_ C.carrier)
    have h2 := MonoidalCategory.rightUnitor_naturality (θ.hom.app p).f
    rw [h1] at h2
    have h3 : (ρ_ (C.functor.obj p).1).hom ≫ (θ.hom.app p).f =
        (ρ_ (C.functor.obj p).1).hom ≫ 𝟙 _ :=
      h2.symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm)
    ext
    exact (cancel_epi (ρ_ (C.functor.obj p).1).hom).1 h3
  · intro h p m
    rw [h p]
    exact MonoidalCategory.id_whiskerRight _ _

end CenteredBimod

end PrTensor
